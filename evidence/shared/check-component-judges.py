"""Check component comparisons of units 9–52 with smh on both pinned checkouts.

For each registered comparison the script runs once in record mode (it still compares
every answer with the Lean model itself) and writes smh recorded cases. smh then checks
those cases and a live run of the same script in probe mode against the semantic model
and the unit's independent rule judge. A further reading of an ambiguous rule runs as a
judge alone; its rejections must have the stated count on each checkout and satisfy the
stated shape, so any change in them fails the check.

The staging tree mirrors the repository: the unit directory and `evidence/shared` are
copied, `lean` links to this repository and `upstream` links to the checkout under test.
"""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

from a_judge_hosts import judge_hosts
from host_baseline import ROOT

SMH = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
ADAPTER = ROOT / "evidence/shared/lean-ops-adapter.py"


def card_issues(row):
    """Unit 35 on the original: issue 3 (the window arrived in more than one page, or a
    cold-recovery result whose durable start is absent needs its declaration's header) or
    issue 4 (two results reuse one call ID and must stay separate cards)."""
    pages = row["input"]["ops"]
    entries = [e for page in pages for e in page]
    starts = {e["start"]["call"]["seq"] for e in entries if "start" in e}
    finishes = [e["finish"] for e in entries if "finish" in e]
    recovered = [f for f in finishes if f["recovery"]]
    ids = [f["result"]["payload"]["id"] for f in finishes]
    return (len(pages) > 1 or any(not starts.intersection(f["result"]["sources"]) for f in recovered)
            or len(ids) != len(set(ids)))


def fork_card_issues(row):
    """Unit 34 on the original: issue 4 (the second step reuses the first call ID) or
    issue 3 (an unstarted call whose header must come from its declaration)."""
    i = row["input"]
    unstarted = i["declarations"][1]["seq"] <= i["boundary"] < i["starts"][1]["seq"]
    return i["declarations"][1]["id"] == i["declarations"][0]["id"] or unstarted


def claimed_unrecorded(row):
    """Units 21 and 23 on the original, issue 2: a claimed message lacks its user/message."""
    ops = row["input"]["ops"]
    return "claim" in ops and "admit" not in ops


def restorable_batch(row):
    """Unit 21 on the original, issue 2: the claimed batch has input to restore."""
    i = row["input"]
    return not (i["admittedStep"] and i["admittedTurn"]) or bool(i.get("extraSteps") or i.get("extraTurns"))


def open_approval(row):
    """Unit 23 on the original, issue 6: an asked approval has no decision."""
    ops = row["input"]["ops"]
    decided = {op["id"] for op in ops if op["answer"] is not None}
    return any(op["answer"] is None and op["id"] not in decided for op in ops)


def version_not_content(row):
    """Unit 25 on the original, issue 7: the served version is not the content's digest."""
    redirects, (final, _) = row["implementation"]["value"]
    return final != row["input"]["file"]["version"]


def owner_inspects(row):
    """Unit 24 on the original, issue 7: the owner opens a content-versioned media URL,
    which the original's metadata versions redirect."""
    return "inspectOwner" in row["input"]["ops"]


def reused_call_id(row):
    """Unit 30 on the original, issue 4: the wake call reuses the cancelled call's ID."""
    return row["input"]["reuse"]


def restart_findings(row):
    """Unit 32 on the original: the rejected batch's log cannot be read back after restart
    (issue 1), and the split Turn's two steps merge into one card (issue 4)."""
    return row["input"]["scenario"] in ("rejected", "split")


def merged_step_cards(row):
    """Units 33 and 36 on the original, issue 4: the two steps reusing one call ID share a card."""
    return row["input"]["boundary"] in ("returned-RESULT_FRESH", "declared-before-start")


def admitted_then_invalid(row):
    """Unit 13 strict D4: an invalid retry after its request ID was admitted, answered as accepted."""
    admitted = False
    for op, step in zip(row["input"]["ops"], row["implementation"]["steps"]):
        if op == "invalidA" and admitted and step["result"] == "accepted":
            return True
        admitted = admitted or step["insertions"][0] > 0
    return False


def recoverable_malformed(row):
    """Unit 39 Q39a: recoverable mode met an unparsable complete line without rejecting it there."""
    return not row["input"]["strict"] and "malformed" in row["input"]["lines"]


def retried_after_new_step(row):
    """Unit 18 per-turn budget (Q18a): retries were used before a new step and the step fails again."""
    ops = row["input"]["ops"]
    if "nextStep" not in ops:
        return False
    before = ops[:ops.index("nextStep")]
    return before.count("transport") > 0 and "transport" in ops[ops.index("nextStep"):]


# Each comparison: the unit directory, its script and Lean flag, the Lean binary, how the
# adapter wraps the model's representation, the judge entry for the governing reading,
# the number of recorded cases, further readings with their expected rejections, and
# `expect`: judge rejections of the governing reading per checkout (a reproduced finding).
COMPARISONS = {
    "9": dict(unit="evidence/approval/unit9-web-approval", script="compare-gateway.mjs", flag="--steps",
              binary="lean/properties/approval/unit9-web-approval/.lake/build/bin/unit9-judge",
              adapter=["--ops", "--steps-output"], judge="judge-gateway", cases=160),
    "13": dict(unit="evidence/turns/unit13-prompt-dedup", script="compare-admission.mjs", flag="--steps",
               binary="lean/properties/turns/unit13-prompt-dedup/.lake/build/bin/unit13-judge",
               adapter=["--steps-output"], judge="judge-admission", cases=204,
               readings={"judge-admission-strict": ({"original": 20, "patched": 20}, admitted_then_invalid)}),
    "15": dict(unit="evidence/approval/unit15-approval-recovery", script="compare-replies.mjs", flag="--steps",
               binary="lean/properties/approval/unit15-approval-recovery/.lake/build/bin/unit15-judge",
               adapter=["--ops", "--steps-output"], judge="judge-replies", cases=32),
    "17": dict(unit="evidence/turns/unit17-stop-boundary", script="compare-pipeline.mjs", flag="--pipeline",
               binary="lean/properties/turns/unit17-stop-boundary/.lake/build/bin/unit17-judge",
               adapter=["--ops", "--steps-output"], judge="judge-pipeline", cases=15),
    # S3 and S4 (late model output, one aborted turn end) are observed through the Web.
    "17-stop": dict(unit="evidence/turns/unit17-stop-boundary", e2e="run.sh", flag="--observe",
                    binary="lean/properties/turns/unit17-stop-boundary/.lake/build/bin/unit17-judge",
                    adapter=None, judge="judge-observe", cases=5,
                    observe=["steps", "beforeApproval", "afterApproval", "baselineBefore", "baselineAfter",
                             "targetBefore", "targetAfter", "followerWrites", "toolCode", "followerCode",
                             "processGone", "lateApprovalDelivered", "lateModelAttempt", "interrupted",
                             "visibleBefore", "visibleAfter", "visibleAfterReload", "assistantText", "modelCalls",
                             "stopAccepted", "endKind", "endCause", "endings"]),
    # M1, M2 and M4 (tentative batches, retried requests, the output limit) through the Web.
    "18-stream": dict(unit="evidence/turns/unit18-model-stream-retry", e2e="run.sh", flag="--observe",
                      binary="lean/properties/turns/unit18-model-stream-retry/.lake/build/bin/unit18-judge",
                      adapter=None, judge="judge-observe", cases=7,
                      observe=["steps", "requests", "retrySteps", "startedRetries", "observedBatches", "failedAttempts",
                               "tentativeBatchesIsolated", "admittedUsers", "calls", "results", "fileWrites",
                               "badFileWrites", "cancelClosedProvider", "endReason", "terminalCount",
                               "visiblePromptCopies", "visibleCorrectTerminal"]),
    "18": dict(unit="evidence/turns/unit18-model-stream-retry", script="compare-retry.mjs", flag="--retry",
               binary="lean/properties/turns/unit18-model-stream-retry/.lake/build/bin/unit18-judge",
               adapter=["--steps-output"], judge="judge-retry", cases=50,
               readings={"judge-retry-per-turn": ({"original": 6, "patched": 6}, retried_after_new_step)}),
    "19": dict(unit="evidence/recovery/unit19-tool-job-results", script="compare-jobs.mjs", flag="--jobs",
               binary="lean/properties/recovery/unit19-tool-job-results/.lake/build/bin/unit19-judge",
               adapter=["--ops"], judge="judge-jobs", cases=61),
    # P1 and P2 (parallel Native and PTC results) through the Web.
    "19-reads": dict(unit="evidence/recovery/unit19-tool-job-results", e2e="run.sh", flag="--observe",
                     binary="lean/properties/recovery/unit19-tool-job-results/.lake/build/bin/unit19-judge",
                     adapter=None, judge="judge-observe", cases=2,
                     observe=["starts", "physicalCompletion", "committedAfter", "beforeHead", "commits", "received",
                              "ids", "parents"]),
    "20-journal": dict(unit="evidence/recovery/unit20-result-stream-recovery", script="compare-journal.mjs",
                       flag="--journal",
                       binary="lean/properties/recovery/unit20-result-stream-recovery/.lake/build/bin/unit20-judge",
                       adapter=["--ops", "--steps-output"], judge="judge-journal", cases=6),
    "20-frames": dict(unit="evidence/recovery/unit20-result-stream-recovery", script="compare-frames.mjs",
                      flag="--frames",
                      binary="lean/properties/recovery/unit20-result-stream-recovery/.lake/build/bin/unit20-judge",
                      adapter=["--ops"], judge="judge-frames", cases=108,
                      # Q20a: both versions also retire a successful attempt's rows by its step end.
                      readings={"judge-frames-strict": ({"original": 0, "patched": 0}, lambda row: True)}),
    # R1–R5 on the Web: reconnect, reload and Session switches around a held reply or result.
    "20-web": dict(unit="evidence/recovery/unit20-result-stream-recovery", e2e="run.sh", flag="--observe",
                   binary="lean/properties/recovery/unit20-result-stream-recovery/.lake/build/bin/unit20-judge",
                   adapter=None, judge="judge-observe", cases=8,
                   observe=["stages", "a", "b", "otherViews", "targetHeld", "recoveryAtRightBoundary",
                            "stayedInOtherSession", "terminalView", "effects", "attempts", "navigations"]),
    "23": dict(unit="evidence/approval/unit23-approval-host-crash", script="compare-windows.mjs", flag="--windows",
               binary="lean/properties/approval/unit23-approval-host-crash/.lake/build/bin/unit23-judge",
               adapter=["--ops"], judge="judge-windows", cases=4),
    "24-interaction": dict(unit="evidence/isolation/unit24-web-identity", script="compare-approval.mjs",
                           flag="--interaction",
                           binary="lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge",
                           adapter=["--ops"], judge="judge-interaction", cases=15),
    "24-peer": dict(unit="evidence/isolation/unit24-web-identity", script="compare-approval.mjs", flag="--peer",
                    binary="lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge",
                    adapter=["--ops"], judge="judge-peer", cases=4),
    # C1–C3 on the Web: two children reuse one call ID under spawn and fork.
    "28-web": dict(unit="evidence/agents/unit28-sibling-agents", e2e="run.sh", flag="--observe",
                   binary="lean/properties/agents/unit28-sibling-agents/.lake/build/bin/unit28-judge",
                   adapter=None, judge="judge-observe", cases=4,
                   observe=["stages", "notices", "modelNotices", "children", "distinctChildren", "tokens"]),
    "28": dict(unit="evidence/agents/unit28-sibling-agents", script="compare-notices.mjs", flag="--notices",
               binary="lean/properties/agents/unit28-sibling-agents/.lake/build/bin/unit28-judge",
               adapter=["--ops"], judge="judge-notices", cases=12),
    "29": dict(unit="evidence/agents/unit29-sibling-cancel", script="compare-siblings.mjs", flag="--siblings",
               binary="lean/properties/agents/unit29-sibling-cancel/.lake/build/bin/unit29-judge",
               adapter=["--ops"], judge="judge-siblings", cases=26),
    # T4 on the Web: a torn result, three Hosts, and a fresh proposal of the same tool.
    "39-web": dict(unit="evidence/recovery/unit39-torn-result", e2e="run.sh", flag="--observe",
                   binary="lean/properties/recovery/unit39-torn-result/.lake/build/bin/unit39-judge",
                   adapter=None, judge="judge-observe", cases=6,
                   observe=["frames", "saved", "passive", "persisted", "lastBoot", "oldGranted", "freshDistinct",
                            "decisions", "beforeWake", "beforeAnswer", "executions", "hosts", "sawUnknown",
                            "modelRequests"],
                   # The fixture loads unit 32's probe and unit 21's flush barrier.
                   **{"with": ["evidence/recovery/unit21-host-crash-recovery", "evidence/recovery/unit32-call-restart"]}),
    "39-framing": dict(unit="evidence/recovery/unit39-torn-result", script="compare-framing.mjs", flag="--framing",
                       binary="lean/properties/recovery/unit39-torn-result/.lake/build/bin/unit39-judge",
                       adapter=["--ops"], judge="judge-framing", cases=930, observe=["seen", "committed", "records"]),
    "39-physical": dict(unit="evidence/recovery/unit39-torn-result", script="compare-framing.mjs", flag="--physical",
                        binary="lean/properties/recovery/unit39-torn-result/.lake/build/bin/unit39-judge",
                        adapter=[], judge="judge-physical", cases=10,
                        readings={"judge-physical-strict": ({"original": 3, "patched": 3}, recoverable_malformed)}),
    # M1–M3 on a real Host: a failed or stopped turn, then an empty continuation prompt.
    "42-web": dict(unit="evidence/turns/unit42-manual-retry", e2e="run.sh", flag="--observe",
                   binary="lean/properties/turns/unit42-manual-retry/.lake/build/bin/unit42-judge",
                   adapter=None, judge="judge-observe", cases=3,
                   observe=["frames", "endings", "users", "requests", "retryAdmitted", "finalRefused", "retryEmpty",
                            "taskOnce", "noToolsOrAutoRetry"],
                   # web-host.ts loads unit 21's flush barrier.
                   **{"with": ["evidence/recovery/unit21-host-crash-recovery"]}),
    "42": dict(unit="evidence/turns/unit42-manual-retry", script="compare-journal.mjs", flag="--journal",
               binary="lean/properties/turns/unit42-manual-retry/.lake/build/bin/unit42-judge",
               adapter=["--ops"], judge="judge-journal", cases=1576, observe=["admitted", "ending", "failedAttempt"]),
    # B1–B5 on the real runtime workers: configured budgets, deadlines and a late callback.
    "44-runtime": dict(unit="evidence/isolation/unit44-ptc-budgets", e2e="run.sh", flag="--observe",
                       binary="lean/properties/isolation/unit44-ptc-budgets/.lake/build/bin/unit44-judge",
                       adapter=None, judge="judge-observe", cases=9,
                       observe=["text", "truncated", "calls", "error", "fresh", "terminalBytes", "stages",
                                "expiredError", "doneError", "outputs"]),
    "44": dict(unit="evidence/isolation/unit44-ptc-budgets", script="compare-ledger.mjs", flag="--entries",
               binary="lean/properties/isolation/unit44-ptc-budgets/.lake/build/bin/unit44-judge",
               adapter=[], judge="judge-entries", cases=680),
    # L1–L3 through a real delivery card: a file at the limit and one byte over it.
    "45-web": dict(unit="evidence/delivery/unit45-large-delivery", e2e="run.sh", flag="--observe",
                   binary="lean/properties/delivery/unit45-large-delivery/.lake/build/bin/unit45-judge",
                   adapter=None, judge="judge-observe", cases=2,
                   observe=["frames", "overLimit", "downloaded", "downloads", "refused", "card", "recordKept"]),
    "45": dict(unit="evidence/delivery/unit45-large-delivery", script="compare-file.mjs", flag="--file",
               binary="lean/properties/delivery/unit45-large-delivery/.lake/build/bin/unit45-judge",
               adapter=[], judge="judge-file", cases=484),
    # H1–H3 through a delivery card served by a real local helper, online and after the link drops.
    "47-web": dict(unit="evidence/delivery/unit47-helper-delivery", e2e="run.sh", flag="--observe",
                   binary="lean/properties/delivery/unit47-helper-delivery/.lake/build/bin/unit47-judge",
                   adapter=None, judge="judge-observe", cases=2,
                   observe=["frames", "reply", "received", "reads", "helperProcess", "hostCopyUnchanged", "feedback",
                            "downloads"]),
    "47": dict(unit="evidence/delivery/unit47-helper-delivery", script="compare-helper.mjs", flag="--artifact",
               binary="lean/properties/delivery/unit47-helper-delivery/.lake/build/bin/unit47-judge",
               adapter=[], judge="judge-artifact", cases=12),
    # P1–P4 on the Web: a PTC program and its write each ask for workspace write.
    "52-web": dict(unit="evidence/approval/unit52-ptc-child-consent", e2e="run.sh", flag="--observe",
                   binary="lean/properties/approval/unit52-ptc-child-consent/.lake/build/bin/unit52-judge",
                   adapter=None, judge="judge-observe", cases=3,
                   observe=["frames", "controls", "presentBeforeAnswer", "asks", "decisions", "decisionsMatchAsks",
                            "uniqueAsks", "children", "content"]),
    "52": dict(unit="evidence/approval/unit52-ptc-child-consent", script="compare-receipts.mjs", flag="--replySteps",
               binary="lean/properties/approval/unit52-ptc-child-consent/.lake/build/bin/unit52-judge",
               adapter=["--ops"], judge="judge-replies", cases=7),
    "49-contract": dict(unit="evidence/gate/unit49-tool-contract", script="contract.ts", flag="--contract",
                        binary="lean/properties/gate/unit49-tool-contract/.lake/build/bin/unit49-judge",
                        adapter=[], judge="judge-contract", cases=16),
    "49-lineage": dict(unit="evidence/gate/unit49-tool-contract", script="compare-lineage.mjs", flag="--lineage",
                       binary="lean/properties/gate/unit49-tool-contract/.lake/build/bin/unit49-judge",
                       adapter=None, judge="judge-lineage", cases=4, observe=["visits", "sameLineage"]),
    "49-fixed-view": dict(unit="evidence/gate/unit49-tool-contract", script="compare-fixed-view.mjs",
                          flag="--fixed-view",
                          binary="lean/properties/gate/unit49-tool-contract/.lake/build/bin/unit49-judge",
                          adapter=[], judge="judge-fixed-view", cases=16),
    "41-windows": dict(unit="evidence/ui/unit41-live-pagination", script="compare-windows.mjs", flag="--windows",
                       binary="lean/properties/ui/unit41-live-pagination/.lake/build/bin/unit41-judge",
                       adapter=[], judge="judge-windows", cases=108),
    "41-redelivery": dict(unit="evidence/ui/unit41-live-pagination", script="compare-windows.mjs", flag="--redelivery",
                          binary="lean/properties/ui/unit41-live-pagination/.lake/build/bin/unit41-judge",
                          adapter=[], judge="judge-redelivery", cases=108),
    "35": dict(unit="evidence/ui/unit35-paged-card", script="compare-windows.mjs", flag="--windows",
               binary="lean/properties/ui/unit35-paged-card/.lake/build/bin/unit35-judge",
               adapter=["--ops"], judge="judge-windows", cases=172,
               # The model follows the original; the fork is the `fixed` variant.
               expect={"original": (122, card_issues, 0)}, variant=True),
    "34": dict(unit="evidence/recovery/unit34-unstarted-step", script="compare-fork.mjs", flag="--fork",
               binary="lean/properties/recovery/unit34-unstarted-step/.lake/build/bin/unit34-judge",
               adapter=None, judge="judge-fork", cases=8, observe=["marker", "repairs", "cards"],
               # The model follows the original, so only the judge rejects it; the fork has a `fixed` variant.
               expect={"original": (4, fork_card_issues, 0)}, variant=True),
    # I2 and I3 on the Web: one batch repeating a call ID, and two steps reusing one.
    "31-web": dict(unit="evidence/agents/unit31-same-turn-calls", e2e="run.sh", flag="--observe",
                   binary="lean/properties/agents/unit31-same-turn-calls/.lake/build/bin/unit31-judge",
                   adapter=None, judge="judge-observe", cases=5,
                   observe=["rejected", "frames", "attempts", "advertised", "dispatched", "results", "terminal",
                            "readable", "cards", "calls", "audit", "ordered", "model", "shown", "reloaded", "actions"],
                   # Issues 1 and 4: the original dispatches the repeated batch and merges the step cards.
                   # The model follows the original, so only the judge rejects it; the fork has a `fixed` variant.
                   expect={"original": (2, lambda row: row["input"]["reuse"], 0)}, variant=True),
    "31": dict(unit="evidence/agents/unit31-same-turn-calls", script="compare-readback.mjs", flag="--readable",
               binary="lean/properties/agents/unit31-same-turn-calls/.lake/build/bin/unit31-judge",
               adapter=[], judge="judge-readable", cases=1600),
    # J1–J4 on the Web follow socket: a reconnect within or behind the retained ring.
    "40-web": dict(unit="evidence/recovery/unit40-job-follow", e2e="run.sh", flag="--observe",
                   binary="lean/properties/recovery/unit40-job-follow/.lake/build/bin/unit40-judge",
                   adapter=None, judge="judge-observe", cases=2,
                   observe=["timelines", "frames", "cursor", "earliest", "terminal", "eofFrames"]),
    "40": dict(unit="evidence/recovery/unit40-job-follow", script="compare-ring.mjs", flag="--ring",
               binary="lean/properties/recovery/unit40-job-follow/.lake/build/bin/unit40-judge",
               adapter=None, judge="judge-ring", cases=1278, observe=["earliest", "next", "lossy", "texts"]),
    # The recovery table on the Web: five crash cuts, two restarts and a wake.
    "21-web": dict(unit="evidence/recovery/unit21-host-crash-recovery", e2e="run.sh", flag="--observe",
                   binary="lean/properties/recovery/unit21-host-crash-recovery/.lake/build/bin/unit21-judge",
                   adapter=None, judge="judge-observe", cases=5,
                   observe=["frames", "beforeEffects", "recoveredEffects", "afterWakeEffects", "beforeUsers",
                            "lastUsers", "recoveredQueue", "recoveredResults", "nextModelUsers",
                            "nextModelResults", "repairEnds", "passiveReadPreservedDisk", "prefixUnchanged",
                            "repairIdempotent", "sameRequestAccepted", "restartModelRequests", "crashes"],
                   # Issue 2: the original loses a claimed input that has no user/message.
                   expect={"original": (1, lambda row: row["input"]["scenario"] == "claimed", 0)}, variant=True),
    "21-restores": dict(unit="evidence/shared", script="compare-cold-repair.mjs", flag="--restores",
                        binary="lean/properties/recovery/unit21-host-crash-recovery/.lake/build/bin/unit21-judge",
                        adapter=["--ops"], judge="judge-restores", cases=7,
                        expect={"original": (1, claimed_unrecorded, 0)}, variant=True),
    "21-targets": dict(unit="evidence/shared", script="compare-cold-repair.mjs", flag="--targets",
                       binary="lean/properties/recovery/unit21-host-crash-recovery/.lake/build/bin/unit21-judge",
                       adapter=[], judge="judge-targets", cases=20,
                       expect={"original": (18, restorable_batch, 0)}, variant=True),
    "23-decisions": dict(unit="evidence/shared", script="compare-cold-repair.mjs", flag="--decisions",
                         binary="lean/properties/approval/unit23-approval-host-crash/.lake/build/bin/unit23-judge",
                         adapter=["--ops"], judge="judge-decisions", cases=25,
                         expect={"original": (16, open_approval, 0)}, variant=True),
    # D3 and D4 (failed deliveries, cold restart) through the Web.
    "22-web": dict(unit="evidence/delivery/unit22-file-delivery", e2e="run.sh", flag="--observe",
                   binary="lean/properties/delivery/unit22-file-delivery/.lake/build/bin/unit22-judge",
                   adapter=None, judge="judge-observe", cases=2,
                   observe=["advertised", "announcementPreserved", "cards", "coldChangeCardCount",
                            "coldDeclarations", "coldDownloaded", "coldFirstCards", "coldMissingReported",
                            "coldModelRequests", "coldOtherCards", "coldSecondCards", "coldSummaryStatus",
                            "declarations", "downloaded", "failedCards", "failureShown", "firstCards", "liveChanges",
                            "missingDownloadDisabled", "missingOpenReported", "missingOpenStatus",
                            "missingToolError", "opened", "otherCards", "otherDownloaded", "secondCards",
                            "toolError"],
                   # web-host.ts loads unit 21's flush barrier.
                   **{"with": ["evidence/recovery/unit21-host-crash-recovery"]}),
    "22": dict(unit="evidence/shared", script="compare-delivery.mjs", flag="--read",
               binary="lean/properties/delivery/unit22-file-delivery/.lake/build/bin/unit22-judge",
               adapter=[], judge="judge-read", cases=6),
    "25-version": dict(unit="evidence/shared", script="compare-delivery.mjs", flag="--version",
                       binary="lean/properties/isolation/unit25-revocation/.lake/build/bin/unit25-judge",
                       adapter=[], judge="judge-version", cases=24,
                       expect={"original": (24, version_not_content, 0)}, variant=True,
                       # The original's metadata versions change with every write; mutate the patched sources.
                       mutate="patched"),
    # O1–O3 on macOS: a real registered application receives the delivered file.
    "48-desktop": dict(unit="evidence/delivery/unit48-desktop-handoff", e2e="run.sh", flag="--observe",
                       binary="lean/properties/delivery/unit48-desktop-handoff/.lake/build/bin/unit48-judge",
                       adapter=None, judge="judge-observe", cases=1,
                       observe=["offers", "targetReceipts", "handlerListed", "receiverProcess"]),
    "48": dict(unit="evidence/shared", script="compare-delivery.mjs", flag="--offers",
               binary="lean/properties/delivery/unit48-desktop-handoff/.lake/build/bin/unit48-judge",
               adapter=[], judge="judge-offers", cases=36),
    "24-policy": dict(unit="evidence/shared", script="compare-viewer-policy.mjs", flag="--policy",
                      binary="lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge",
                      adapter=None, judge="judge-policy", cases=4, observe=["timeline", "answer", "files"]),
    "24-routes": dict(unit="evidence/shared", script="compare-viewer-policy.mjs", flag="--routeSteps",
                      binary="lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge",
                      adapter=["--ops"], judge="judge-route-steps", cases=85,
                      expect={"original": (45, owner_inspects, 0)}, variant=True),
    # V3 (the owner's job survives a viewer's revocation) through the Web.
    "25-web": dict(unit="evidence/isolation/unit25-revocation", e2e="run.sh", flag="--observe",
                   binary="lean/properties/isolation/unit25-revocation/.lake/build/bin/unit25-judge",
                   adapter=None, judge="judge-observe", cases=1,
                   observe=["stages", "viewerBefore", "oldStreamDenied", "newStreamDenied", "ownerFinalStatus",
                            "ownerOutput", "sameFinalJob", "exitCode", "effects"]),
    "25-jobs": dict(unit="evidence/shared", script="compare-viewer-policy.mjs", flag="--job-visibility",
                    binary="lean/properties/isolation/unit25-revocation/.lake/build/bin/unit25-judge",
                    adapter=["--ops"], judge="judge-job-visibility", cases=31),
    # Units 10, 11, 12 and 16 drive the real Web Host through the review-trace suite.
    "10": dict(unit="evidence/shared", e2e="run-review-traces.sh", env=["DSH_REVIEW_UNITS=10"], flag="--steps",
               binary="lean/properties/approval/unit10-auto-review-switch/.lake/build/bin/unit10-judge",
               adapter=["--ops", "--steps-output"], judge="judge-steps", cases=5),
    "11": dict(unit="evidence/shared", e2e="run-review-traces.sh", env=["DSH_REVIEW_UNITS=11"], flag="--steps",
               binary="lean/properties/approval/unit11-auto-review-reload/.lake/build/bin/unit11-judge",
               adapter=["--ops", "--steps-output"], judge="judge-steps", cases=4),
    # T1–T4 on the Web: unloading tool plugins and withdrawing the projection service mid-turn.
    "12-web": dict(unit="evidence/gate/unit12-tool-removal", e2e="run.sh", flag="--observe",
                   binary="lean/properties/gate/unit12-tool-removal/.lake/build/bin/unit12-judge",
                   adapter=None, judge="judge-observe", cases=3,
                   observe=["stages", "removals", "oldGetterInactive", "hostInactiveProjection", "reviewAbort",
                            "retainedPreset", "oldAutoAvailable", "presets", "reviews", "callCount", "turnEnd",
                            "cancelCause", "results"]),
    "12": dict(unit="evidence/shared", e2e="run-review-traces.sh", env=["DSH_REVIEW_UNITS=12"], flag="--steps",
               binary="lean/properties/gate/unit12-tool-removal/.lake/build/bin/unit12-judge",
               adapter=["--ops", "--steps-output"], judge="judge-steps", cases=4),
    "16": dict(unit="evidence/shared", e2e="run-review-traces.sh", env=["DSH_REVIEW_UNITS=16"], flag="--steps",
               binary="lean/properties/approval/unit16-auto-review-failure/.lake/build/bin/unit16-judge",
               adapter=["--ops", "--steps-output"], judge="judge-steps", cases=9),
    "27": dict(unit="evidence/agents/unit27-concurrent-lineage", e2e="run.sh", flag="--observe",
               binary="lean/properties/agents/unit27-concurrent-lineage/.lake/build/bin/unit27-judge",
               adapter=None, judge="judge-observe", cases=4,
               observe=["paths", "checkpoints", "whileHeld", "a", "b", "distinctTokens"]),
    "30": dict(unit="evidence/agents/unit30-child-rewake", e2e="run.sh", flag="--observe",
               binary="lean/properties/agents/unit30-child-rewake/.lake/build/bin/unit30-judge",
               adapter=None, judge="judge-observe", cases=5,
               observe=["frames", "stopAccepted", "afterStop", "released", "woken", "whileDraining", "barrier",
                        "bodies", "order", "requests", "returned", "header", "descriptors", "keys", "audit", "ends",
                        "diskNotices", "modelNotices", "modelValues", "modelResults", "oldValueToModel",
                        "oldValueOnDisk", "oldValueShown", "shown", "reloaded"],
               expect={"original": (4, reused_call_id, 0)}, variant=True),
    "32": dict(unit="evidence/recovery/unit32-call-restart", e2e="run.sh", flag="--observe",
               binary="lean/properties/recovery/unit32-call-restart/.lake/build/bin/unit32-judge",
               adapter=None, judge="judge-observe", cases=2,
               # Turn projections carry Host sequence numbers; the rule judge reads them.
               observe=["frames", "servedBeforeCrash", "crashPreserved", "coldReadError", "coldEqualsDisk", "newProcess",
                        "effectsBeforeCrash", "effectsAfterReopen", "requests", "requestsAfterReopen", "followup",
                        "finalServed", "prefixKept", "requestIds", "warmCards", "coldCards", "refreshed", "finalCards",
                        "providerErrors"],
               # The model follows the original, so only the judge rejects it; the fork has a `fixed` variant.
               expect={"original": (2, restart_findings, 0)}, variant=True,
               # The original lacks the duplicate-ID admission (issue 1); patches and mutants
               # change that fix, so mutation runs on the fixed checkout.
               mutate="patched",
               # run.sh loads unit 21's flush barrier.
               **{"with": ["evidence/recovery/unit21-host-crash-recovery"]}),
    "33": dict(unit="evidence/recovery/unit33-interrupted-step", e2e="run.sh", flag="--observe",
               binary="lean/properties/recovery/unit33-interrupted-step/.lake/build/bin/unit33-judge",
               adapter=None, judge="judge-observe", cases=1,
               observe=["accepted", "frames", "barrierEffects", "crashPreserved", "newProcess", "passiveComplete",
                        "readLeftDisk", "prefixKept", "repair", "declarations", "calls", "before", "cold", "errorCodes",
                        "terminal", "cards", "refreshed", "adopt", "reopened", "finalEffects", "requests",
                        "providerErrors"],
               # The model follows the original, so only the judge rejects it; the fork has a `fixed` variant.
               expect={"original": (1, merged_step_cards, 0)}, variant=True,
               # step-crash.ts loads unit 32's probe and unit 21's flush barrier.
               **{"with": ["evidence/recovery/unit21-host-crash-recovery", "evidence/recovery/unit32-call-restart"]}),
    # F2–F4 on the Web: the second step's call is declared but never started at the crash.
    "34-web": dict(unit="evidence/recovery/unit34-unstarted-step", e2e="run.sh", flag="--observe",
                   binary="lean/properties/recovery/unit34-unstarted-step/.lake/build/bin/unit34-judge",
                   adapter=None, judge="judge-observe", cases=1,
                   observe=["accepted", "frames", "barrierEffects", "crashPreserved", "newProcess", "passiveComplete",
                        "readLeftDisk", "prefixKept", "repair", "declarations", "calls", "before", "cold", "errorCodes",
                        "terminal", "cards", "refreshed", "adopt", "reopened", "finalEffects", "requests",
                        "providerErrors"],
                   # Issues 3 and 4: the original loses the unstarted card's header and merges the cards.
                   expect={"original": (1, lambda row: True, 0)}, variant=True,
                   **{"with": ["evidence/recovery/unit21-host-crash-recovery", "evidence/recovery/unit32-call-restart"]}),
    "36": dict(unit="evidence/ui/unit36-paged-unknown", e2e="run.sh", flag="--observe",
               binary="lean/properties/ui/unit36-paged-unknown/.lake/build/bin/unit36-judge",
               adapter=None, judge="judge-observe", cases=3,
               observe=["accepted", "frames", "barrierEffects", "crashPreserved", "newProcess", "passiveComplete",
                        "readLeftDisk", "prefixKept", "repair", "declarations", "calls", "before", "cold", "errorCodes",
                        "terminal", "cards", "refreshed", "adopt", "reopened", "finalEffects", "requests",
                        "providerErrors", "stages"],
               expect={"original": (3, lambda row: row["input"]["mode"] in ("together", "separate", "declaration-only"), 0)},
               variant=True,
               **{"with": ["evidence/recovery/unit21-host-crash-recovery", "evidence/recovery/unit32-call-restart",
                           "evidence/recovery/unit33-interrupted-step"]}),
    "38": dict(unit="evidence/recovery/unit38-job-host-crash", e2e="run.sh", flag="--observe",
               binary="lean/properties/recovery/unit38-job-host-crash/.lake/build/bin/unit38-judge",
               adapter=None, judge="judge-observe", cases=4,
               observe=["accepted", "readSaved", "cancelled", "afterStop", "killed", "follow", "turnEnds", "requests",
                        "disk", "frames", "cold", "runs", "processes", "requestsAfterCrash", "providerErrors"],
               # Issue 9: a job still running at the crash gets no settlement record. The model
               # follows the original, so only the judge rejects it; the fork has a `fixed` variant.
               expect={"original": (1, lambda row: row["input"]["mode"] == "running", 0)}, variant=True,
               **{"with": ["evidence/recovery/unit21-host-crash-recovery"]}),
    "43": dict(unit="evidence/turns/unit43-external-stop", e2e="run.sh", flag="--observe",
               binary="lean/properties/turns/unit43-external-stop/.lake/build/bin/unit43-judge",
               adapter=None, judge="judge-observe", cases=3,
               observe=["frames", "abortedMidway", "pendingEnds", "pendingResults", "starts", "results", "ends",
                        "external", "requests"]),
    "46": dict(unit="evidence/turns/unit46-stop-crash-redelivery", e2e="run.sh", flag="--observe",
               binary="lean/properties/turns/unit46-stop-crash-redelivery/.lake/build/bin/unit46-judge",
               adapter=None, judge="judge-observe", cases=2,
               observe=["receipts", "frames", "beforeCrash", "reopened", "calls", "results", "effects",
                        "modelRequests", "providerErrors"],
               **{"with": ["evidence/recovery/unit21-host-crash-recovery"]}),
    "50": dict(unit="evidence/isolation/unit50-ptc-network", e2e="run.sh", flag="--observe",
               binary="lean/properties/isolation/unit50-ptc-network/.lake/build/bin/unit50-judge",
               adapter=None, judge="judge-observe", cases=3,
               observe=["control", "controlHops", "hops", "proxyRequests", "destinationRequests", "response", "runError"],
               **{"with": ["evidence/isolation/unit8-network-isolation"]}),
    "51": dict(unit="evidence/isolation/unit51-ptc-admission", e2e="run.sh", flag="--observe",
               binary="lean/properties/isolation/unit51-ptc-admission/.lake/build/bin/unit51-judge",
               adapter=None, judge="judge-observe", cases=8,
               observe=["confines", "confinedHeap", "spawnedHeap", "sandboxExec", "limitReported", "spawns", "accepted",
                        "outcome", "wireBytes", "samples", "pair", "next"]),
    # I3 (every stage and record of a call names it) through the Web.
    "26-web": dict(unit="evidence/gate/unit26-call-identity", e2e="run.sh", flag="--observe",
                   binary="lean/properties/gate/unit26-call-identity/.lake/build/bin/unit26-judge",
                   adapter=None, judge="judge-observe", cases=2, observe=["rows"]),
    "26": dict(unit="evidence/shared", script="compare-call-visits.mjs", flag="--visits",
               binary="lean/properties/gate/unit26-call-identity/.lake/build/bin/unit26-judge",
               adapter=[], judge="judge-visits", cases=8),
    # H1–H3 on the Web approval path: one identity through every stage and record.
    "37-web": dict(unit="evidence/gate/unit37-hook-identity", e2e="run.sh", flag="--observe",
                   binary="lean/properties/gate/unit37-hook-identity/.lake/build/bin/unit37-judge",
                   adapter=None, judge="judge-observe", cases=5,
                   observe=["stages", "sameIdentity", "agentPresent", "approvalMatches", "durableCalls",
                            "requestMatches", "sourcedAtStart", "ordered", "outcome", "failed", "bodyResult",
                            "challenges"]),
    "37": dict(unit="evidence/shared", script="compare-call-visits.mjs", flag="--ordinary",
               binary="lean/properties/gate/unit37-hook-identity/.lake/build/bin/unit37-judge",
               adapter=[], judge="judge-ordinary", cases=8),
    "14-claims": dict(unit="evidence/turns/unit14-queue-claim", script="compare-claims.mjs", flag="--claims",
                      binary="lean/properties/turns/unit14-queue-claim/.lake/build/bin/unit14-judge",
                      adapter=[], judge="judge-claims", cases=496),
    "14-changes": dict(unit="evidence/turns/unit14-queue-claim", script="compare-claims.mjs", flag="--changes",
                       binary="lean/properties/turns/unit14-queue-claim/.lake/build/bin/unit14-judge",
                       adapter=["--ops"], judge="judge-changes", cases=781),
}


def stage(directory, host, unit):
    if not (directory / "upstream").exists():
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "upstream").symlink_to(host.resolve(), target_is_directory=True)
        (directory / "lean").symlink_to(ROOT / "lean", target_is_directory=True)
        shutil.copytree(ROOT / "evidence/shared", directory / "evidence/shared",
                        ignore=shutil.ignore_patterns("__pycache__"))
    target = directory / unit
    if not target.exists():
        shutil.copytree(ROOT / unit, target, ignore=shutil.ignore_patterns("mutate.*", "*.log"))
    return target


def stage_comparison(directory, host, c):
    """Stage a comparison's unit and the other unit directories it reads (`with`), and the
    pinned revisions, by which a unit's run.sh picks the model variant for its checkout."""
    stage(directory, host, "evidence/baseline")
    for other in c.get("with", []):
        stage(directory, host, other)
    return stage(directory, host, c["unit"])


def node_command(host, script, flag, mode):
    loader = host / "node_modules/tsx/dist/loader.mjs"
    return ["env", f"SMH_MODE={mode}", f"SMH_FLAG={flag}", f"TSX_TSCONFIG_PATH={host / 'tsconfig.json'}",
            "node", "--import", str(loader), script]


def subject_command(c, host, mode):
    """The command that records (`record`) or answers smh (`probe`) for comparison `c`.

    A comparison with `e2e` runs a Vitest suite on the real Host instead of a node script:
    Vitest owns standard input and output, so smh reaches it through `e2e-implementation.py`."""
    if "e2e" not in c:
        return node_command(host, c["script"], c["flag"], mode)
    suite = ["env", *c.get("env", []), "sh", c["e2e"]]
    if mode == "record":
        return ["env", "SMH_MODE=record", f"SMH_FLAG={c['flag']}", *suite]
    return ["python3", str(ROOT / "evidence/shared/e2e-implementation.py"), c["flag"], *suite]


def observed(c):
    """Compared output fields: a unit may name them; otherwise the wrapper's single field."""
    return c.get("observe") or (["steps"] if "--steps-output" in (c["adapter"] or []) else ["value"])


def semantics_command(c, label=""):
    lean = str(ROOT / c["binary"])
    # The model follows the original; a unit whose fork differs by design names a `fixed`
    # model variant, which the fork's checkout is compared with.
    variant = ["fixed"] if c.get("variant") and label.startswith("patched") else []
    # `adapter` None: the Lean entry already speaks smh's object representation.
    return (["python3", str(ADAPTER), *c["adapter"], lean, c["flag"], *variant] if c["adapter"] is not None
            else [lean, c["flag"], *variant])


def config_for(name, label, host, cases_file, judge=None, live=True):
    c = COMPARISONS[name]
    config = {"cases": cases_file, "recorded": "recorded-" + label, "compareErrors": True,
              "semantics": shlex.join(semantics_command(c, label)),
              # Rule judges read the smh representation directly.
              "judge": shlex.join([str(ROOT / c["binary"]), judge or c["judge"]])}
    config["observe"] = observed(c)
    if live:
        config["implementations"] = {"live-" + label: shlex.join(subject_command(c, host, "probe"))}
        if "e2e" in c:
            config["timeout"] = 3600
            config["jobs"] = 1
    return config


def smh_check(target, config, args=()):
    report = target / "report.json"
    run = subprocess.run([SMH, "check", config, "--show", "1", "--report", report, *args], cwd=target,
                         stdout=subprocess.PIPE, text=True)
    if run.returncode not in (0, 1):
        raise RuntimeError(run.stdout)
    return json.loads(report.read_text())


def check(directory, host, label, which, names):
    for name in names:
        c = COMPARISONS[name]
        target = stage_comparison(directory, host, c)
        tag = c["flag"].replace("-", "_")
        cases = target / f"cases{tag}.jsonl"
        cases.unlink(missing_ok=True)
        subprocess.run(subject_command(c, host, "record"), cwd=target,
                       env={**os.environ, "SMH_RECORD": str(cases)}, check=True, stdout=subprocess.DEVNULL)
        config = target / f"smh{tag}.json"
        config.write_text(json.dumps(config_for(name, label, host, cases.name)))
        data = smh_check(target, config)
        # A finding reproduced on the original: its model differs from nothing (the model
        # follows that version) but the judge rejects the stated cases of the stated shape.
        # The model follows the patched version, so the original may also differ from it there.
        rejections, shape, differences = (c.get("expect", {}).get(which, (0, None)) + (None,))[:3]
        differences = differences or 0
        for subject, result in data["results"].items():
            rows = result["rejections"]
            if (data["run"]["cases"] != c["cases"] or result["truncated"] or result["mismatchCount"] != differences
                    or result["rejectionCount"] != rejections or len(rows) != rejections
                    or (shape is not None and not all(shape(row) for row in rows))):
                raise ValueError(f"unit {name} {subject}: {result['mismatchCount']} model differences, "
                                 f"{result['rejectionCount']} judge rejections on {data['run']['cases']} cases")
        print(f"{label} unit {name}: {c['cases']} recorded and live cases, {differences} model differences, "
              f"{rejections} judge rejections", flush=True)
        for judge, (expected, shape) in c.get("readings", {}).items():
            config.write_text(json.dumps(config_for(name, label, host, cases.name, judge, live=False)))
            result = smh_check(target, config, ["--semantics", ""])["results"]["recorded-" + label]
            rows = result["rejections"]
            if (result["rejectionCount"] != expected[which] or result["truncated"]
                    or len(rows) != expected[which] or not all(shape(row) for row in rows)):
                raise ValueError(f"unit {name} {judge}: {result['rejectionCount']} rejections, "
                                 f"expected {expected[which]} of the recorded shape")
            print(f"{label} unit {name} {judge}: {expected[which]}/{c['cases']} rejected, all of the recorded shape",
                  flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("units", nargs="*", default=list(COMPARISONS))
    names = parser.parse_args().units
    with tempfile.TemporaryDirectory() as name:
        for patched, label, host in judge_hosts(Path(name)):
            check(Path(name) / label, host, label, "patched" if patched else "original", names)


if __name__ == "__main__":
    main()
