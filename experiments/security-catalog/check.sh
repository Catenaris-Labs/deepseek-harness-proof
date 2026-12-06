#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
: "${LSC_ROOT:?set LSC_ROOT to the built LemmaScript checkout}"
: "${PI_ROOT:?set PI_ROOT to the pinned Pi source tree}"
lsc=$(CDPATH='' cd -- "$LSC_ROOT" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_TOOLCHAIN=$(cat "$lsc/lean-toolchain")
libs=$(cd "$lsc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$libs"
node "$here/extract.cjs" "$lsc" "$PI_ROOT" "$root/upstream" "$work"
node "$here/extract-pi-mcp-discovery.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-mcp-discovery-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/extract-pi-mcp-refresh.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/extract-pi-mcp-oauth-store.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-mcp-store-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/extract-pi-mcp.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-mcp-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/extract-pi-auth-diagnostic.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/extract-pi-print.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-print-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/extract-pi-check-output.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-check-output-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/extract-pty-exit.cjs" "$lsc" "$root/upstream" "$work"
node "$here/pty-exit-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-job-exit.cjs" "$lsc" "$root/upstream" "$work"
node "$here/job-exit-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-systemd-scope.cjs" "$lsc" "$root/upstream" "$work"
node "$here/systemd-scope-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-fallback-range.cjs" "$lsc" "$root/upstream" "$work"
node "$here/fallback-range-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-process-exit.cjs" "$lsc" "$root/upstream" "$work"
node "$here/process-exit-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-write-cancel.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-turn-evidence.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-account-tasks.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-catalog-flight.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-account-flight.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-grant-yaml.cjs" "$lsc" "$root/upstream" "$work"
node "$here/grant-yaml-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/approval-source-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/approval-profile-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/web-approval-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/approval-race-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/permission-branch-compare.cjs" "$lsc" "$PI_ROOT" "$root/upstream" "$work"
node "$here/compare.cjs" "$lsc" "$PI_ROOT" "$root/upstream" "$work"
node "$here/remote-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/refusal-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/pi-deepseek-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-extension-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-trust-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-trust-store-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-trust-cache-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-prompt-files-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-invocation-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-share-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-edit-splice-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-export-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-checkpoint-event-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-write-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-summary-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-trigger-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-secrecy-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-disk-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-context-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-branch-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/recovery-key-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-sdk-source.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-sdk-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-block-assembly.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-block-assembly-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-replay-writer.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-replay-writer-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-replay-envelope.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-thinking-prefix.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dsh-responses-options.cjs" "$lsc" "$root/upstream" "$work"
node "$here/pi-image-context-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/image-request-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/image-offload-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/surface-rewrite-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/cold-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/fork-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/zip-attachments-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/zip-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/markdown-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/step-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/tool-scope-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/reply-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/web-search-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/delegation-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/settings-view-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/default-preset-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-child-settlement.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-notice-journal.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-structured-capture.cjs" "$lsc" "$root/upstream" "$work"
node "$here/structured-capture-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-dispatch-guards.cjs" "$lsc" "$root/upstream" "$work"
node "$here/extract-approval-projection.cjs" "$lsc" "$root/upstream" "$work"
node "$here/preset-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/resource-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/account-wire-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/policy-cache-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/policy-persistence-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/policy-publication-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/child-start-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/delegation-preset-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/cordis-invoke-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/cordis-gateway-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/host-panel-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/host-settlement-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/host-approval-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/scoped-registration-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/preset-switch-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/scope-lineage-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/account-unary-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/account-watch-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/account-identity-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/account-route-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/log-scan-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/journal-retry-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/writer-publication-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/journal-route-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/checkpoint-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/stored-memo-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/writer-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/downlink-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/event-feed-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/key-authorization-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/launch-credentials-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/relay-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/interrupt-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/upload-storage-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/secret-file-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/signin-exchange-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/credential-rpc-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/credential-refresh-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/record-equality-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/stock-event-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/mux-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/prompt-history-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/receipt-binding-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/raw-upload-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/gateway-cancel-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/gateway-apply-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/descriptor-registry-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/http-routing-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/host-admission-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/pi-session-audit-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-nested-audit-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-replay-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/file-watch-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/watch-scope-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/byte-preview-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/file-mutations-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/file-write-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/escalation-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/windows-grant-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/windows-native-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/registry-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/journal-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/pi-oauth-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-oauth-transport-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-grant-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-rotation-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-error-display-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-auth-header-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-builtin-hook-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-payload-hook-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-responses-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-options-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-wire-compare.cjs" "$PI_ROOT" "$work"
node "$here/inference-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/spill-cleanup-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/spill-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/search-result-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/egress-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/credential-compare.cjs" "$lsc" "$PI_ROOT" "$root/upstream" "$work"
node "$here/slot-reference-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/executor-entry-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/batch-admission-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/snapshot-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/waterfall-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/binding-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/approval-log-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/dispatch-signals-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/approval-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/../permission-entry/extract.cjs" "$lsc" "$PI_ROOT/packages/agent/src/agent-loop.ts" "$root/upstream" "$work"
node "$here/../permission-entry/compare.cjs" "$lsc" "$PI_ROOT/packages/agent/src/agent-loop.ts" "$root/upstream" "$work"
cp "$here/PiCompactionFailure.lean" "$here/PiCheckpointEvent.lean" "$here/PiSessionWrite.lean" "$here/PiSummaryRequest.lean" "$here/PiCompactionTrigger.lean" "$here/PiContextSecrecy.lean" "$here/PiDiskRecovery.lean" "$here/PiContextProjection.lean" "$here/WriterPublication.lean" "$here/SdkJournal.lean" "$here/JournalRoute.lean" "$here/CordisClientCall.lean" "$here/CordisInvoke.lean" "$here/CordisJson.lean" "$here/CordisWire.lean" "$here/CordisGateway.lean" "$work/"
cp "$here/HostPanel.lean" "$here/HostSettlement.lean" "$here/HostApproval.lean" "$here/DynamicTools.lean" "$here/DshLiveApproval.lean" "$here/DshSdkDispatch.lean" "$here/DshSdkEvents.lean" "$here/DshBlockAssembly.lean" "$here/DshReplayWriter.lean" "$here/DshReplayEnvelope.lean" "$here/DshThinkingPrefix.lean" "$here/DshResponsesOptions.lean" "$here/DshResponsesImages.lean" "$here/PresetSwitch.lean" "$here/ScopeLineage.lean" "$here/ScopedRegistration.lean" "$here/DelegationPreset.lean" "$here/ChildStart.lean" "$here/PolicyPersistence.lean" "$here/PolicyPublication.lean" "$here/PolicyHistory.lean" "$here/PresetHistory.lean" "$here/ApprovalProjection.lean" "$here/RestoredDispatch.lean" "$here/StructuredCapture.lean" "$here/ChildSettlement.lean" "$here/NoticeJournal.lean" "$here/NoticeRecovery.lean" "$here/StoredMemo.lean" "$here/PolicyCache.lean" "$here/AccountUnary.lean" "$here/Refusal.lean" "$here/PolicyWarnings.lean" "$here/StockEvents.lean" "$here/RecordEquality.lean" "$here/CredentialRefresh.lean" "$here/SecretFile.lean" "$here/CredentialRpc.lean" "$here/RecordMutation.lean" "$here/CredentialRecordFile.lean" "$here/CredentialRefFile.lean" "$here/JournalIO.lean" "$here/JournalRetry.lean" "$here/ColdRewrite.lean" "$here/ColdReopen.lean" "$here/ShellLaunch.lean" "$here/ShellProfiles.lean" "$here/WindowsGrant.lean" "$here/WindowsRunner.lean" "$here/WindowsNative.lean" "$here/SearchJournal.lean" "$here/SearchCredentialResult.lean" "$here/KeyAuthorization.lean" "$here/LaunchCredentials.lean" "$here/AccountWire.lean" "$here/AccountWatch.lean" "$here/AccountIdentity.lean" "$here/AccountRoute.lean" "$here/LogScan.lean" "$here/PromptCheckpoint.lean" "$here/PromptHistory.lean" "$here/ReceiptBinding.lean" "$here/RawUpload.lean" "$here/GatewayCancel.lean" "$here/GatewayApply.lean" "$here/DescriptorRegistry.lean" "$here/RecoveryKeys.lean" "$here/SlotReferences.lean" "$here/BatchAdmission.lean" "$here/BatchAdmissionFixtures.lean" "$here/Waterfall.lean" "$here/ApprovalLifetime.lean" "$here/SpillCleanup.lean" "$here/SpillStorage.lean" "$here/SpillPreview.lean" "$here/ToolCompletion.lean" "$here/SearchBatch.lean" "$here/SearchResult.lean" "$here/SettingsNotice.lean" "$here/SettingsView.lean" "$here/DefaultPreset.lean" "$here/ApprovalCheckpoint.lean" "$here/ApprovalLog.lean" "$here/FilesCleanup.lean" "$here/FilesTransport.lean" "$here/Inference.lean" "$here/ModelListing.lean" "$here/PiBatch.lean" "$here/PiDeepSeek.lean" "$here/PiRedirect.lean" "$here/PiExtensions.lean" "$here/PiTrust.lean" "$here/PiTrustStore.lean" "$here/PiTrustCache.lean" "$here/PiPromptFiles.lean" "$here/PiPromptRequest.lean" "$here/PiPromptReplay.lean" "$here/PiInvocation.lean" "$here/Downlink.lean" "$here/NotificationTrace.lean" "$here/EventFeed.lean" "$here/MuxAdmission.lean" "$here/HttpRouting.lean" "$here/HostAdmission.lean" "$here/PiSessionAudit.lean" "$here/PiNestedAudit.lean" "$here/PiNestedReceipt.lean" "$here/PiResultPublication.lean" "$here/PiStockWrite.lean" "$here/PiWriteQueue.lean" "$here/PiStockRead.lean" "$here/PiExport.lean" "$here/PiShare.lean" "$here/PiEditSplice.lean" "$here/PiEditMatch.lean" "$here/PiShareTransport.lean" "$here/PiReplay.lean" "$here/JsText.lean" "$here/WebPermissionCommand.lean" "$here/WatchInvocation.lean" "$here/BytePreview.lean" "$here/ByteOptions.lean" "$here/ByteAccess.lean" "$here/WatchScope.lean" "$here/FileWatch.lean" "$here/FileReport.lean" "$here/FileMutation.lean" "$here/FileWrite.lean" "$here/Escalation.lean" "$here/SessionRegistry.lean" "$here/JournalSeq.lean" "$here/PiOAuth.lean" "$here/PiOAuthTransport.lean" "$here/PiGrant.lean" "$here/PiRotation.lean" "$here/PiResponses.lean" "$here/PiBodyValue.lean" "$here/PiObjectKeys.lean" "$here/PiStrictSchema.lean" "$here/PiTranscript.lean" "$here/PiBodyHelpers.lean" "$here/PiBody.lean" "$here/PiJSONNumber.lean" "$here/PiJSONWire.lean" "$here/PiRequestTools.lean" "$here/PiPayloadHook.lean" "$here/PiBuiltinHooks.lean" "$here/PiAuthHeaders.lean" "$here/PiErrorDisplay.lean" "$here/PiConnectionDisplay.lean" "$here/PiStreamFailure.lean" "$here/PiFinalArguments.lean" "$here/UploadIndex.lean" "$here/UploadStorage.lean" "$here/RelayReplay.lean" "$here/Relay.lean" "$here/Interrupt.lean" "$here/Authorization.lean" "$here/WebEgress.lean" "$here/StepAdmission.lean" "$here/ApprovalBinding.lean" "$here/Checkpoint.lean" "$here/PiBranchFile.lean" "$here/SeedEvent.lean" "$here/ToolRecord.lean" "$here/SurfaceRewrite.lean" "$here/ImageOffload.lean" "$here/ImageRequest.lean" "$here/PiImageContext.lean" "$here/RestoreHeader.lean" "$here/ColdRestore.lean" "$here/Fork.lean" "$here/ZipAttachments.lean" "$here/ZipExport.lean" "$here/MarkdownExport.lean" "$here/ToolScope.lean" "$here/Replies.lean" "$here/WebSearch.lean" "$here/Delegation.lean" "$here/Presets.lean" "$here/AuditQueue.lean" "$here/Credentials.lean" "$here/../permission-entry/PermissionProof.lean" "$here/ExecutorEntry.lean" "$here/Approval.lean" "$here/DispatchSignals.lean" "$here/DispatchReport.lean" "$here/ResultOwner.lean" "$here/ResultJournal.lean" "$here/ResultReadback.lean" "$here/RecoveryClaim.lean" "$here/ResumeStability.lean" "$here/PiRestoreTools.lean" "$here/PiPendingTools.lean" "$here/PiToolSearchAuthority.lean" "$here/PiQueuedEntry.lean" "$here/PiToolPolicy.lean" "$here/BranchSemantics.lean" "$here/PermissionTranslation.lean" "$here/StockToolFields.lean" "$here/SnapshotIsolation.lean" "$here/SnapshotFreeze.lean" "$here/ApprovalRace.lean" "$here/WebApproval.lean" "$here/ApprovalProfile.lean" "$here/ApprovalSources.lean" "$here/ApprovalInFlight.lean" "$here/SignInExchange.lean" "$here/SignInTransport.lean" "$here/SignInAccountUse.lean" "$here/GrantYaml.lean" "$here/GrantYamlDocument.lean" "$here/GrantLogout.lean" "$here/AccountFlight.lean" "$here/CatalogFlight.lean" "$here/AccountTasks.lean" "$here/TurnEvidence.lean" "$here/WriteCancel.lean" "$here/ProcessExit.lean" "$here/FallbackRange.lean" "$here/SystemdScope.lean" "$here/JobExit.lean" "$here/PtyExit.lean" "$here/PiCheckOutput.lean" "$here/PiPrint.lean" "$here/PiAuthDiagnostic.lean" "$here/PiMcpAuthority.lean" "$here/PiMcpRedirect.lean" "$here/PiMcpClientAuth.lean" "$here/PiMcpDiscovery.lean" "$here/PiMcpRecovery.lean" "$here/PiMcpRefresh.lean" "$here/PiMcpOAuthStore.lean" "$here/Proofs.lean" "$here/Remote.lean" "$here/ResourceResolution.lean" "$work/"
cd "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiContextProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiDiskProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiSecrecyProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiTriggerProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiCompactionFailureProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiCheckpointEventProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiSummaryProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean RawUploadProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ReceiptBindingProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PromptHistoryProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PromptCheckpointProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean LogScanProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SignInExchangeProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SignInTransportProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean GrantYamlProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean AccountFlightProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CatalogFlightProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean AccountTasksProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean TurnEvidenceProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean WriteCancelProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ProcessExitProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean FallbackRangeProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SystemdScopeProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean JobExitProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PtyExitProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiCheckOutputProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiPrintProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiAuthDiagnosticProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiMcpProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiMcpRedirectProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiMcpStoreProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiMcpRefreshProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiMcpRecoveryProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiMcpDiscoveryProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiMcpClientAuthProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean AccountWireProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PolicyCacheProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ApprovalProjectionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DispatchGuardsProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean StructuredCaptureProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ChildSettlementProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean NoticeJournalProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean StoredMemoProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PolicyPersistenceProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ChildStartProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DelegationPresetProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ScopedRegistrationProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean LaunchCredentialProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean KeyAuthorizationProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SearchCredentialProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ColdRewriteProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ShellLaunchProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean WindowsGrantProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean WindowsRunnerProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean WindowsNativeProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiNestedProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiStockWriteProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiStockReadProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiExportProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiShareProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiEditSpliceProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiEditMatchProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean JournalCursorProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SearchJournalProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CredentialRefreshProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SecretFileProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CredentialRpcProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CredentialRefFileProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CredentialRecordFileProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean RecordMutationProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DynamicToolsProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean HostApprovalProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean HostSettlementProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CordisInvokeProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CordisClientCallProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean JournalRouteProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean WriterPublicationProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ScopeLineageProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PresetSwitchProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean AccountUnaryProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean AccountWatchProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean AccountIdentityProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean AccountRouteProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean GatewayCancelProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean GatewayApplyProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DescriptorRegistryProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean RecoveryKeyProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SlotReferencesProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ExecutorEntryProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean BatchAdmissionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean WaterfallProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SnapshotProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ApprovalLifetimeProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SpillCleanupProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SpillProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ToolCompletionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DispatchReportProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ResultOwnerProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SearchResultProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DefaultPresetProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SettingsViewProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ApprovalLogProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean FilesProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean InferenceProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CatalogProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DownlinkProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean EventFeedProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean MuxProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean HttpRoutingProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean HostAdmissionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiDeepSeekProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiRedirectProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiFormProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiGrantProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiRotationProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiResponsesProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiOptionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiTranscriptProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiWireProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiPayloadHookProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiBuiltinResourceProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiAuthHeaderProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiErrorDisplayProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiConnectionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiStreamFailureProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiFinalArgumentsProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean InterruptProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean RelayProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SeedEventProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ToolRecordProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SurfaceRewriteProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ImageOffloadProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ImageRequestProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiImageContextProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DshResponsesImageProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DshOptionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DshPrefixProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DshReplayProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DshWriterProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DshAssemblyProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DshSdkProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean DshDispatchProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean RestoreHeaderProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean RestoreCutProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean RelayReplayProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean UploadIndexProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiExtensionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiTrustProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiPromptRequestProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiTrustStoreProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiPendingToolProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiQueueProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiToolPolicyProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ApprovalResolutionProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean WebApprovalProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ApprovalProfileProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean ApprovalSourceProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiRestoreToolProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiInvocationProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiBatchProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiFileProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiReplayProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean CommandProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean FileWatchProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean BytePreviewProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean FileReportProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean FileMutationProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean FileWriteProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean EscalationProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean SecurityProgram.ts
node "$lsc/tools/dist/lsc.js" gen --backend=lean PermissionProgram.ts
cp "$here/audit/CatalogAxioms.lean" .
lean -j 1 -DwarningAsError=true -o CatalogAxioms.olean CatalogAxioms.lean
compile_module() {
  mod=$1
  lean -j 1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  printf 'import «%s»\n' "$mod" >> compiled-imports
  printf ' «%s»' "$mod" >> compiled-modules
}

for mod in PermissionProgram.types PermissionProof SecurityProgram.types SecurityProgram.def Proofs PiTrustProgram.types PiTrustProgram.def PiTrust PiExtensionProgram.types PiExtensionProgram.def PiExtensions PiToolDefaults PiInvocationProgram.types PiInvocationProgram.def PiInvocation HostAdmissionProgram.types HostAdmissionProgram.def HostStatus HostAdmission PiFileProgram.types PiFileProgram.def PiFilePlan PiSessionAudit PiReplayProgram.types PiReplayProgram.def PiReplayData PiReplayControl PiReplay PiBatchProgram.types PiBatchProgram.def PiBatchData PiBatch JournalSeq JsText PiOAuth WebRequestData Authorization CatalogData CatalogProgram.types CatalogProgram.def ModelListing InferenceProgram.types InferenceProgram.def Inference FilesProgram.types FilesProgram.def FilesTransport PiDeepSeekProgram.types PiDeepSeekProgram.def PiDeepSeek PiRedirectProgram.types PiRedirectProgram.def PiRedirect PiFormProgram.types PiFormProgram.def PiOAuthTransport PiGrantProgram.types PiGrantProgram.def PiGrant PiRotationProgram.types PiRotationProgram.def PiRotation PiResponsesProgram.types PiResponsesProgram.def PiResponses PiOptionProgram.types PiOptionProgram.def PiBodyValue PiObjectKeys PiTranscriptProgram.types PiTranscriptProgram.def PiStrictSchema PiTranscript PiBodyHelpers PiBodyCode PiBody PiWireProgram.types PiWireProgram.def PiJSONNumber PiJSONWire PiRequestTools PiPayloadHookProgram.types PiPayloadHookProgram.def PiHookRegistrations PiPayloadHook PiBuiltinResourceProgram.types PiBuiltinResourceProgram.def PiBuiltinHooks PiAuthHeaderProgram.types PiAuthHeaderProgram.def PiAuthHeaders FilesCleanup WebEgress SearchResultProgram.types SearchResultProgram.def SearchResult SearchBatch ToolCompletionProgram.types ToolCompletionProgram.def ToolCompletion SpillProgram.types SpillProgram.def SpillStorage PiTrustStoreProgram.types PiTrustStoreProgram.def PiTrustStore PiTrustCache PiPromptFiles PiPromptRequestProgram.types PiPromptRequestProgram.def PiPromptRequest PiPromptReplay SpillPreview SpillCleanupProgram.types SpillCleanupProgram.def SpillCleanup Remote ResourceResolution Presets DefaultPresetProgram.types DefaultPresetProgram.def DefaultPreset SettingsViewProgram.types SettingsViewProgram.def SettingsView CommandProgram.types CommandProgram.def WebPermissionData WebPermissionCommand Fork PiBranchFile Approval DispatchSignals ExecutorEntryProgram.types ExecutorEntryProgram.def ExecutorEntry ApprovalLogProgram.types ApprovalLogProgram.def ApprovalLog RelayReplayProgram.types RelayReplayProgram.def RestoreCutProgram.types RestoreCutProgram.def RestoreHeaderProgram.types RestoreHeaderProgram.def RestoreHeader ToolRecordProgram.types ToolRecordProgram.def ToolRecord SurfaceRewriteProgram.types SurfaceRewriteProgram.def SurfaceRewrite ImageOffloadProgram.types ImageOffloadProgram.def ImageOffload SeedEventProgram.types SeedEventProgram.def SeedEvent ColdRestore RecoveryKeyProgram.types RecoveryKeyProgram.def RecoveryKeys SessionRegistry EscalationProgram.types EscalationProgram.def Escalation FileWriteProgram.types FileWriteProgram.def FileWrite FileMutationProgram.types FileMutationProgram.def FileMutation FileReportProgram.types FileReportProgram.def FileReport FileWatchProgram.types FileWatchProgram.def FileWatch Delegation WebSearch Replies ToolScope ZipExport ZipAttachments MarkdownExport Credentials AuditQueue Checkpoint ApprovalCheckpoint ApprovalBinding ApprovalLifetimeProgram.types ApprovalLifetimeProgram.def ApprovalLifetime WaterfallProgram.types WaterfallProgram.def Waterfall BatchAdmissionProgram.types BatchAdmissionProgram.def BatchAdmission SlotReferencesProgram.types SlotReferencesProgram.def SlotReferences BatchAdmissionFixtures StepAdmission HttpNames HttpRoutingProgram.types HttpRoutingProgram.def HttpRouting RawUploadProgram.types RawUploadProgram.def RawUpload ReceiptBindingProgram.types ReceiptBindingProgram.def ReceiptBinding PromptHistoryProgram.types PromptHistoryProgram.def PromptHistory PromptCheckpointProgram.types PromptCheckpointProgram.def PromptCheckpoint LogScanProgram.types LogScanProgram.def LogScan AccountRouteProgram.types AccountRouteProgram.def AccountRoute AccountIdentityProgram.types AccountIdentityProgram.def AccountIdentity DescriptorRegistryProgram.types DescriptorRegistryProgram.def DescriptorRegistry GatewayApplyProgram.types GatewayApplyProgram.def GatewayApply WatchScope BytePreviewProgram.types BytePreviewProgram.def BytePreview ByteOptions GeneratedByteAccess ByteAccess GeneratedWatch WatchInvocation AccountWatchProgram.types AccountWatchProgram.def AccountWatch GatewayCancelProgram.types GatewayCancelProgram.def GatewayCancel MuxBinding MuxProgram.types MuxProgram.def MuxAdmission EventFeedProgram.types EventFeedProgram.def EventFeed DownlinkWire DownlinkProgram.types DownlinkProgram.def Downlink NotificationTrace SettingsNotice AccountWireProgram.types AccountWireProgram.def AccountWireLayout AccountWire AccountUnaryProgram.types AccountUnaryProgram.def AccountUnaryData AccountUnary RefusalData Refusal PolicyWarningData PolicyWarnings PolicyCacheProgram.types PolicyCacheProgram.def PolicyCache PolicyPersistenceProgram.types PolicyPersistenceProgram.def PolicyPersistence PolicyPublication PolicyHistory PresetHistory ApprovalProjectionProgram.types ApprovalProjectionProgram.def ApprovalProjection DispatchGuardsProgram.types DispatchGuardsProgram.def RestoredDispatch StructuredCaptureProgram.types StructuredCaptureProgram.def StructuredCapture ChildSettlementProgram.types ChildSettlementProgram.def ChildSettlement NoticeJournalProgram.types NoticeJournalProgram.def NoticeJournal NoticeRecovery StoredMemoProgram.types StoredMemoProgram.def StoredMemo ChildStartProgram.types ChildStartProgram.def ChildStart DelegationPresetProgram.types DelegationPresetProgram.def DelegationPreset ScopedRegistrationProgram.types ScopedRegistrationProgram.def ScopedRegistration ScopeLineageProgram.types ScopeLineageProgram.def ScopeLineage PresetSwitchProgram.types PresetSwitchProgram.def PresetSwitch StockEventData StockEvents RecordEqualityProgram RecordEquality CredentialRefreshProgram.types CredentialRefreshProgram.def CredentialRefreshData CredentialRefresh SecretFileProgram.types SecretFileProgram.def SecretFileData SecretFile CredentialRpcProgram.types CredentialRpcProgram.def CredentialRpcData CredentialRpc CredentialRefFileProgram.types CredentialRefFileProgram.def CredentialRefFile CredentialRecordFileProgram.types CredentialRecordFileProgram.def CredentialRecordFile RecordMutationProgram.types RecordMutationProgram.def RecordMutation LaunchCredentialProgram.types LaunchCredentialProgram.def LaunchCredentialData LaunchCredentials KeyAuthorizationProgram.types KeyAuthorizationProgram.def KeyAuthorizationData KeyAuthorization SearchCredentialProgram.types SearchCredentialProgram.def SearchCredentialData SearchCredentialResult SearchJournalProgram.types SearchJournalProgram.def SearchJournalData SearchJournal JournalIO JournalRetryFlow JournalCursorProgram.types JournalCursorProgram.def JournalRetry ColdRewriteProgram.types ColdRewriteProgram.def ColdRewriteOrder ColdRewrite ColdReopen ShellLaunchProgram.types ShellLaunchProgram.def ShellLaunchData ShellLaunch ShellProfileData ShellProfiles WindowsGrantProgram.types WindowsGrantProgram.def WindowsGrantData WindowsGrant WindowsRunnerProgram.types WindowsRunnerProgram.def WindowsRunnerData WindowsRunner WindowsNativeProgram.types WindowsNativeProgram.def WindowsNativeData WindowsNative PiNestedProgram.types PiNestedProgram.def PiNestedData PiNestedAudit PiNestedReceipt PiResultData PiResultPublication PiStockWriteProgram.types PiStockWriteProgram.def PiStockWriteData PiStockWrite PiWriteQueue PiStockReadProgram.types PiStockReadProgram.def PiStockReadData PiStockRead PiExportProgram.types PiExportProgram.def PiExportData PiExport PiShareProgram.types PiShareProgram.def PiShareData PiShare PiShareTransportData PiShareTransport PiEditSpliceProgram.types PiEditSpliceProgram.def PiEditSpliceData PiEditSplice PiEditMatchProgram.types PiEditMatchProgram.def PiEditMatchData PiEditMatch PiErrorDisplayProgram.types PiErrorDisplayProgram.def PiErrorDisplay PiConnectionProgram.types PiConnectionProgram.def PiConnectionDisplay PiStreamFailureProgram.types PiStreamFailureProgram.def PiStreamFailure PiFinalArgumentsProgram.types PiFinalArgumentsProgram.def PiFinalArguments UploadIndexProgram.types UploadIndexProgram.def UploadIndex UploadStorage InterruptProgram.types InterruptProgram.def Interrupt RelayProgram.types RelayProgram.def Relay RelayReplay ImageRequestProgram.types ImageRequestProgram.def ImageRequest PiImageContextProgram.types PiImageContextProgram.def PiImageContext DshResponsesImageProgram.types DshResponsesImageProgram.def DshResponsesImages DshOptionProgram.types DshOptionProgram.def DshCatalogRows DshResponsesOptions DshPrefixProgram.types DshPrefixProgram.def DshThinkingPrefix DshReplayProgram.types DshReplayProgram.def DshReplaySource DshReplayEnvelope DshWriterProgram.types DshWriterProgram.def DshWriterSource DshReplayWriter DshAssemblyProgram.types DshAssemblyProgram.def DshAssemblySource DshBlockAssembly DshSdkProgram.types DshSdkProgram.def DshSdkSource DshSdkEvents DshDispatchProgram.types DshDispatchProgram.def DshSdkDispatch DshLiveApproval DynamicToolsProgram.types DynamicToolsProgram.def DynamicTools HostApprovalProgram.types HostApprovalProgram.def HostApproval HostSettlementProgram.types HostSettlementProgram.def HostSettlement HostPanel CordisJson CordisWire GeneratedCordisGateway CordisGateway CordisInvokeProgram.types CordisInvokeProgram.def CordisInvoke ClientCallLayout CordisClientCallProgram.types CordisClientCallProgram.def CordisClientCall JournalRouteProgram.types JournalRouteProgram.def JournalRouteUpdates JournalRoute SdkJournal WriterPublicationProgram.types WriterPublicationProgram.def WriterPublicationLayout WriterPublication PiContextProgram.types PiContextProgram.def PiContextProjection PiDiskProgram.types PiDiskProgram.def PiDiskRecovery PiSecrecyProgram.types PiSecrecyProgram.def PiContextText PiContextSecrecy PiTriggerProgram.types PiTriggerProgram.def PiCompactionTrigger PiSummaryProgram.types PiSummaryProgram.def PiSummaryText PiSummaryRequest PiCheckpointRow PiSessionWrite PiCheckpointEventProgram.types PiCheckpointEventProgram.def PiCheckpointEventData PiCheckpointEvent PiCompactionFailureProgram.types PiCompactionFailureProgram.def PiFailureData PiCompactionFailure DispatchReportProgram.types DispatchReportProgram.def DispatchReport ResultOwnerProgram.types ResultOwnerProgram.def ResultOwner ResultJournalFields ResultJournal ResultEventFields ResultReadback RecoveryClaim ResumeStability PiRestoreToolProgram.types PiRestoreTools PiPendingToolProgram.types PiPendingTools PiToolSearchAuthority PiQueueProgram.types PiQueuedEntry PiToolPolicyProgram.types PiToolPolicy BranchSemantics PermissionBranchAST PermissionTranslation StockToolFields SnapshotProgram.types SnapshotProgram.def SnapshotIsolation SnapshotFreeze ApprovalResolutionProgram.types ApprovalRace WebApprovalProgram.types WebApproval ApprovalProfileProgram.types ApprovalProfile ApprovalSourceProgram.types ApprovalSources ApprovalInFlight SignInExchangeProgram.types SignInExchange SignInTransportProgram.types SignInTransport SignInAccountUse GrantYamlProgram.types GrantYaml GrantYamlDocument GrantLogout AccountFlightProgram.types AccountFlight CatalogFlightProgram.types CatalogFlight AccountTasksProgram.types AccountTasks TurnEvidenceProgram.types TurnEvidence WriteCancelProgram.types WriteCancel ProcessExitProgram.types ProcessExit FallbackRangeProgram.types FallbackRange SystemdScopeProgram.types SystemdScope JobExitProgram.types JobExit PtyExitProgram.types PtyExit PiCheckOutputProgram.types PiCheckOutput PiPrintProgram.types PiPrint PiAuthDiagnosticProgram.types PiAuthDiagnostic PiMcpProgram.types PiMcpAuthority PiMcpRedirectProgram.types PiMcpRedirect PiMcpStoreProgram.types PiMcpOAuthStore PiMcpRefreshProgram.types PiMcpRefresh PiMcpRecoveryProgram.types PiMcpRecovery PiMcpDiscoveryProgram.types PiMcpDiscovery PiMcpClientAuthProgram.types PiMcpClientAuth; do
  compile_module "$mod"
done
# LemmaScript emits a definition module alongside each generated types module.
# Include both in the compiled-environment audit, even for proofs using only Pure.
for types_file in ./*.types.lean; do
  program=${types_file#./}
  mod=${program%.types.lean}.def
  if ! grep -Fxq "import «${mod}»" compiled-imports; then
    compile_module "$mod"
  fi
done
node "$here/../lemmascript-catalog/method-refinements.cjs" "$lsc" "$work" ./*.ts
compile_module MethodRefinements
cp "$here/../permission-entry/MethodPermissions.lean" "$here/../permission-entry/PermissionIR.lean" "$here/../permission-entry/SourcePermissions.lean" .
compile_module MethodPermissions
node "$here/../permission-entry/permission-ir.cjs" "$lsc" "$work"
compile_module PermissionIR
compile_module PermissionIRProofs
compile_module SourcePermissions
cp "$here/../lemmascript-catalog/ProjectionExpr.lean" .
node "$here/../lemmascript-catalog/projection-semantics.cjs" "$lsc" ProjectionBodies.lean ./*.ts
node "$here/../lemmascript-catalog/projection-observations.cjs" "$lsc" ProjectionObservations.lean ./*.ts
compile_module ProjectionExpr
compile_module ProjectionBodies
cp "$here/ProjectedSecurity.lean" .
compile_module ProjectedSecurity
cp "$here/CredentialListIR.lean" "$here/CredentialList.lean" .
node "$here/credential-list-source.cjs" "$lsc" "$PI_ROOT" "$root/upstream" "$work"
node "$here/credential-list-compare.cjs" "$lsc" "$PI_ROOT" "$root/upstream" "$work"
compile_module CredentialListIR
compile_module CredentialListSource
compile_module CredentialList
cp "$here/PiReadonly.lean" .
node "$here/pi-readonly-source.cjs" "$lsc" "$PI_ROOT" "$work"
compile_module PiReadonlyPredicates
compile_module PiReadonly
node "$here/pi-readonly-compare.cjs" "$lsc" "$PI_ROOT" "$work"
cp "$here/PiShared.lean" "$here/PiSharedLock.lean" .
node "$here/pi-shared-source.cjs" "$lsc" "$PI_ROOT" "$work"
compile_module PiSharedPredicates
compile_module PiShared
compile_module PiSharedLock
node "$here/pi-shared-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-shared-lock-compare.cjs" "$lsc" "$PI_ROOT" "$work"
cp "$here/PiRevision.lean" .
node "$here/pi-revision-source.cjs" "$lsc" "$PI_ROOT" "$work"
compile_module PiRevisionSource
compile_module PiRevision
node "$here/pi-revision-compare.cjs" "$lsc" "$PI_ROOT" "$work"
cp "$here/RestrictionHistory.lean" .
node "$here/restriction-source.cjs" "$lsc" "$root/upstream" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean RestrictionProgram.ts
compile_module RestrictionProgram.types
compile_module RestrictionProgram.def
compile_module RestrictionHistory
node "$here/restriction-compare.cjs" "$lsc" "$root/upstream" "$work"
cp "$here/RestrictionOwner.lean" "$here/RestoredRestriction.lean" .
node "$here/restriction-owner-source.cjs" "$lsc" "$root/upstream" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean EffectOwnerProgram.ts
compile_module EffectOwnerProgram.types
compile_module EffectOwnerProgram.def
compile_module FreshRestrictionSource
compile_module RestrictionOwner
compile_module RestoredRestriction
node "$here/restriction-owner-compare.cjs" "$lsc" "$root/upstream" "$work"
cp "$here/NestedCleanup.lean" "$here/NestedCompletion.lean" "$here/NestedCallbacks.lean" .
node "$here/nested-cleanup-source.cjs" "$lsc" "$root/upstream" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean NestedCleanupProgram.ts
compile_module NestedCleanupProgram.types
compile_module NestedCleanupProgram.def
compile_module NestedCleanup
compile_module NestedCompletion
compile_module NestedCallbacks
cp "$here/SharedCleanup.lean" "$here/SharedVisibility.lean" "$here/SharedCompletion.lean" .
node "$lsc/tools/dist/lsc.js" gen --backend=lean SharedCleanupProgram.ts
compile_module SharedCleanupProgram.types
compile_module SharedCleanupProgram.def
compile_module SharedCleanup
compile_module SharedVisibility
compile_module SharedCompletion
node "$here/nested-cleanup-compare.cjs" "$lsc" "$root/upstream" "$work"
cp "$here/SetupRollback.lean" "$here/ChildRollback.lean" "$here/ColdRollback.lean" .
node "$here/setup-rollback-source.cjs" "$lsc" "$root/upstream" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean RollbackProgram.ts
compile_module RollbackProgram.types
compile_module RollbackProgram.def
compile_module RollbackOrder
compile_module SetupRollback
compile_module ChildRollback
compile_module ColdRollback
node "$here/setup-rollback-compare.cjs" "$lsc" "$root/upstream" "$work"
cp "$here/PiResumePrivacy.lean" "$here/PiResumeTerminal.lean" .
node "$here/pi-resume-source.cjs" "$lsc" "$PI_ROOT" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiResumeProgram.ts
compile_module PiResumeProgram.types
compile_module PiResumeProgram.def
compile_module PiResumePrivacy
compile_module PiResumeTerminal
node "$here/pi-resume-compare.cjs" "$lsc" "$PI_ROOT" "$work"
cp "$here/PiChildEnv.lean" .
node "$here/pi-child-env-source.cjs" "$lsc" "$PI_ROOT" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiChildEnvProgram.ts
compile_module PiChildEnvProgram.types
compile_module PiChildEnvProgram.def
compile_module PiChildEnv
node "$here/pi-child-env-compare.cjs" "$lsc" "$PI_ROOT" "$work"
cp "$here/PiRuntimeOverlay.lean" .
node "$here/pi-overlay-source.cjs" "$lsc" "$PI_ROOT" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiOverlayProgram.ts
compile_module PiOverlayProgram.types
compile_module PiOverlayProgram.def
compile_module PiRuntimeOverlay
cp "$here/PiRequestKey.lean" .
node "$here/pi-request-key-source.cjs" "$lsc" "$PI_ROOT" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiRequestKeyProgram.ts
compile_module PiRequestKeyProgram.types
compile_module PiRequestKeyProgram.def
compile_module PiRequestKey
cp "$here/ApprovalEffects.lean" "$here/ApprovedWrite.lean" "$here/ApprovedEdit.lean" .
compile_module ApprovalEffects
compile_module ApprovedWrite
node "$here/approved-edit-source.cjs" "$lsc" "$root/upstream" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean ApprovedEditProgram.ts
compile_module ApprovedEditProgram.types
compile_module ApprovedEditProgram.def
compile_module ApprovedEdit
cp "$here/ApprovalDisplay.lean" "$here/BatchEditDisplay.lean" .
node "$here/approval-display-source.cjs" "$lsc" "$root/upstream" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean ApprovalDisplayProgram.ts
compile_module ApprovalDisplayProgram.types
compile_module ApprovalDisplayProgram.def
compile_module ApprovalDisplay
compile_module BatchEditDisplay
cp "$here/TrajectoryResultOrigin.lean" .
node "$here/trajectory-origin-source.cjs" "$lsc" "$root/upstream" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean TrajectoryOriginProgram.ts
compile_module TrajectoryOriginProgram.types
compile_module TrajectoryOriginProgram.def
compile_module TrajectoryResultOrigin
node "$here/trajectory-origin-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/approval-display-compare.cjs" "$lsc" "$root/upstream" "$work"
cp "$here/PiFederation.lean" .
node "$here/pi-federation-source.cjs" "$lsc" "$PI_ROOT" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiFederationProgram.ts
compile_module PiFederationProgram.types
compile_module PiFederationProgram.def
compile_module PiFederation
node "$here/pi-federation-compare.cjs" "$lsc" "$PI_ROOT" "$work"
cp "$here/JsonStringBoundary.lean" "$here/FederationClient.lean" "$here/FederationTokenCache.lean" .
node "$here/pi-federation-cache-source.cjs" "$lsc" "$PI_ROOT" "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean PiFederationCacheProgram.ts
compile_module PiFederationCacheProgram.types
compile_module PiFederationCacheProgram.def
compile_module JsonStringBoundary
compile_module FederationClient
compile_module FederationTokenCache
cp "$here/FederationRejection.lean" .
compile_module FederationRejection
node "$here/pi-federation-rejection-compare.cjs" "$lsc" "$PI_ROOT" "$work"
node "$here/pi-federation-cache-compare.cjs" "$lsc" "$PI_ROOT" "$work"
# Inspect the compiled environment independently of the human-readable list
# of named specifications, including imported and private dependencies.
{
  cat compiled-imports
  echo 'import CatalogAxioms'
  printf '#audit_modules'
  cat compiled-modules
  printf '\n'
} > AuditCompiled.lean
lean -j 1 -DwarningAsError=true AuditCompiled.lean

for oracle in TrajectoryOriginObservations BatchEditDisplayObservations ApprovalDisplayObservations ApprovedEditObservations FederationRejectionObservations FederationCacheObservations PiFederationObservations ApprovedWriteChainObservations ApprovedWriteObservations PiRequestKeyObservations PiRequestKeyRedirectObservations PiOverlayObservations PiOverlayRedirectObservations PiChildEnvObservations PiResumeObservations SetupRollbackObservations NestedCleanupObservations RestrictionOwnerObservations RestrictionObservations PiRevisionObservations PiSharedObservations PiSharedLockObservations PiReadonlyObservations CredentialListObservations ProjectionObservations BodyObservations SnapshotObservations PiMcpClientAuthObservations PiMcpDiscoveryObservations PiMcpRecoveryObservations PiMcpRefreshObservations PiMcpStoreObservations PiMcpRedirectObservations PiMcpObservations PiPrintObservations PiCheckOutputObservations PtyExitObservations JobExitObservations SystemdScopeObservations FallbackRangeObservations ProcessExitObservations WriteCancelObservations TurnEvidenceObservations AccountTasksObservations CatalogFlightObservations AccountFlightObservations GrantLogoutObservations GrantYamlLoginObservations GrantYamlObservations SignInAccountUseObservations SignInDeviceObservations SignInTransportObservations SignInExchangeObservations ApprovalFlightObservations ApprovalSourceObservations ApprovalRosterDispatchObservations ApprovalProfileObservations WebApprovalObservations ApprovalRaceObservations PermissionBranchObservations PiToolPolicyObservations PiQueueObservations PiPendingToolObservations PiToolSearchAuthorityObservations PiRestoreToolObservations ResumeStabilityObservations RecoveryClaimObservations ResultReadbackObservations ResultJournalObservations ResultOwnerObservations DispatchReportObservations DispatchSignalObservations PiCompactionFailureObservations PiCheckpointEventObservations PiWriteObservations PiSummaryObservations PiTriggerObservations PiSecrecyObservations PiDiskObservations PiContextObservations WriterPublicationObservations JournalRouteApprovalObservations JournalRouteObservations CordisClientCallObservations CordisInvokeObservations CordisInvokeHttpObservations CordisGatewayObservations HostPanelObservations HostSettlementObservations HostApprovalObservations DynamicToolsObservations DshSdkObservations DshAssemblyObservations DshWriterObservations DshReplayObservations DshThinkingObservations DshOptionsObservations PiImageContextObservations ImageRequestObservations ImageOffloadObservations SurfaceRewriteObservations ChildSettlementObservations NoticeJournalObservations NoticeRecoveryObservations StoredMemoObservations StructuredCaptureObservations PresetSwitchObservations ScopeLineageObservations ScopedRegistrationObservations DelegationPresetObservations ChildStartObservations PolicyPersistenceObservations PolicyPublicationObservations PolicyHistoryObservations PresetHistoryObservations ApprovalProjectionObservations PolicyCacheObservations AccountUnaryObservations RefusalObservations PolicyWarningObservations AccountWireObservations AccountWatchObservations AccountIdentityObservations AccountRouteObservations LogScanObservations PromptCheckpointObservations PromptHistoryObservations ReceiptBindingObservations RawUploadObservations GatewayCancelObservations GatewayApplyObservations DescriptorRegistryObservations RecoveryKeyObservations SlotReferenceObservations SpillCleanupObservations SpillSearchObservations SpillObservations ToolCompletionObservations SearchBatchObservations SearchResultObservations SettingsNoticeObservations SettingsViewObservations DefaultPresetObservations PiDeepSeekObservations PiRedirectObservations PiExtensionObservations PiTrustObservations PiTrustStoreObservations PiTrustCacheObservations PiPromptFilesObservations PiPromptRequestObservations PiPromptReplayObservations CatalogObservations RemoteObservations PresetObservations ForkObservations PiBranchObservations ColdObservations DelegationObservations WebSearchObservations ReplyObservations ToolScopeObservations ZipObservations ZipAttachmentObservations MarkdownObservations ResolutionObservations ExecutorEntryObservations ApprovalObservations CredentialObservations WriterObservations CheckpointObservations BindingObservations ApprovalLifetimeObservations WaterfallObservations WaterfallBindingObservations BatchAdmissionObservations BatchApprovalObservations StepObservations EgressObservations PiOAuthObservations PiOAuthTransportObservations PiGrantObservations PiRotationObservations PiResponsesObservations PiStrictSchemaObservations PiTranscriptObservations PiBodyObservations PiOptionObservations PiWireObservations PiBodyBytesObservations PiRequestToolsObservations PiPayloadHookObservations PiBuiltinHookObservations PiAuthHeaderObservations PiErrorDisplayObservations PiConnectionObservations PiStreamFailureObservations PiFinalArgumentsObservations UploadIndexObservations UploadStorageObservations InterruptObservations RelayObservations RelayReplayObservations JournalObservations RegistryObservations FileWriteObservations FileMutationObservations FileReportObservations FileWatchObservations WatchScopeObservations BytePreviewObservations ByteWireObservations ByteAccessObservations WatchInvocationObservations EditWatchObservations EscalationObservations CommandObservations PiReplayObservations PiFileObservations HostAdmissionObservations HttpRoutingObservations MuxObservations EventFeedObservations DownlinkObservations PiInvocationObservations PiBatchObservations ModelListingObservations InferenceObservations FilesObservations FilesCleanupObservations ApprovalLogObservations ApprovalEntryObservations ApprovalCheckpointObservations RecordEqualityObservations StockEventObservations CredentialRefreshObservations SecretFileObservations CredentialRpcObservations CredentialRefFileObservations CredentialRecordFileObservations RecordMutationObservations LaunchCredentialObservations KeyAuthorizationObservations SearchCredentialResultObservations SearchJournalObservations JournalRetryObservations ColdRewriteObservations ShellLaunchObservations WindowsGrantObservations WindowsNativeObservations PiNestedObservations PiStockWriteObservations PiStockReadObservations PiExportObservations PiShareObservations PiShareTransportObservations PiEditSpliceObservations PiEditMatchObservations; do
  lean -j 1 -DwarningAsError=true "$oracle.lean"
  echo "$oracle: $(grep -c '^#guard' "$oracle.lean") matched the source"
done
{
  echo 'import PiCompactionFailure'
  echo 'import PiCheckpointEvent'
  echo 'import PiSessionWrite'
  echo 'import PiSummaryRequest'
  echo 'import PiCompactionTrigger'
  echo 'import PiContextSecrecy'
  echo 'import PiDiskRecovery'
  echo 'import PiContextProjection'
  echo 'import WriterPublication'
  echo 'import SdkJournal'
  echo 'import JournalRoute'
  echo 'import CordisClientCall'
  echo 'import CordisInvoke'
  echo 'import CordisGateway'
  echo 'import HostPanel'
  echo 'import HostSettlement'
  echo 'import HostApproval'
  echo 'import DynamicTools'
  echo 'import DshLiveApproval'
  echo 'import DshSdkDispatch'
  echo 'import DshSdkEvents'
  echo 'import DshBlockAssembly'
  echo 'import DshReplayWriter'
  echo 'import DshReplayEnvelope'
  echo 'import DshThinkingPrefix'
  echo 'import DshResponsesOptions'
  echo 'import DshResponsesImages'
  echo 'import PiImageContext'
  echo 'import ImageRequest'
  echo 'import ImageOffload'
  echo 'import SpillCleanup'
  echo 'import NotificationTrace'
  echo 'import EventFeed'
  echo 'import MuxAdmission'
  echo 'import SignInTransport'
  echo 'import SignInAccountUse'
  echo 'import GrantYaml'
  echo 'import GrantYamlDocument'
  echo 'import GrantLogout'
  echo 'import AccountFlight'
  echo 'import CatalogFlight'
  echo 'import AccountTasks'
  echo 'import TurnEvidence'
  echo 'import WriteCancel'
  echo 'import ProcessExit'
  echo 'import FallbackRange'
  echo 'import SystemdScope'
  echo 'import JobExit'
  echo 'import PtyExit'
  echo 'import PiCheckOutput'
  echo 'import PiPrint'
  echo 'import PiAuthDiagnostic'
  echo 'import PiMcpAuthority'
  echo 'import PiMcpRedirect'
  echo 'import PiMcpClientAuth'
  echo 'import PiMcpDiscovery'
  echo 'import PiMcpRecovery'
  echo 'import PiMcpRefresh'
  echo 'import PiMcpOAuthStore'
  echo 'import SignInExchange'
  echo 'import AccountWire'
  echo 'import ChildStart'
  echo 'import DelegationPreset'
  echo 'import ScopedRegistration'
  echo 'import PresetSwitch'
  echo 'import ScopeLineage'
  echo 'import PolicyPersistence'
  echo 'import PolicyPublication'
  echo 'import PolicyHistory'
  echo 'import PresetHistory'
  echo 'import ChildSettlement'
  echo 'import NoticeJournal'
  echo 'import NoticeRecovery'
  echo 'import StoredMemo'
  echo 'import StructuredCapture'
  echo 'import RestoredDispatch'
  echo 'import ApprovalProjection'
  echo 'import PolicyCache'
  echo 'import AccountUnary'
  echo 'import Refusal'
  echo 'import PolicyWarnings'
  echo 'import StockEvents'
  echo 'import RecordEquality'
  echo 'import CredentialRefresh'
  echo 'import SecretFile'
  echo 'import CredentialRpc'
  echo 'import RecordMutation'
  echo 'import CredentialRecordFile'
  echo 'import CredentialRefFile'
  echo 'import ColdReopen'
  echo 'import ShellProfiles'
  echo 'import WindowsRunner'
  echo 'import WindowsNative'
  echo 'import PiResultPublication'
  echo 'import PiWriteQueue'
  echo 'import PiStockRead'
  echo 'import PiExport'
  echo 'import PiShare'
  echo 'import PiEditSplice'
  echo 'import PiEditMatch'
  echo 'import PiShareTransport'
  echo 'import JournalRetry'
  echo 'import SearchJournal'
  echo 'import SearchCredentialResult'
  echo 'import KeyAuthorization'
  echo 'import LaunchCredentials'
  echo 'import AccountWatch'
  echo 'import AccountIdentity'
  echo 'import AccountRoute'
  echo 'import LogScan'
  echo 'import PromptCheckpoint'
  echo 'import PromptHistory'
  echo 'import ReceiptBinding'
  echo 'import RawUpload'
  echo 'import GatewayCancel'
  echo 'import GatewayApply'
  echo 'import DescriptorRegistry'
  echo 'import HttpRouting'
  echo 'import HostAdmission'
  echo 'import SettingsNotice'
  echo 'import SettingsView'
  echo 'import DefaultPreset'
  echo 'import PiDeepSeek'
  echo 'import PiRedirect'
  echo 'import PiExtensions'
  echo 'import PiTrust'
  echo 'import PiTrustStore'
  echo 'import PiTrustCache'
  echo 'import PiPromptFiles'
  echo 'import PiPromptRequest'
  echo 'import PiPromptReplay'
  echo 'import PiPendingTools'
  echo 'import PiToolSearchAuthority'
  echo 'import PiQueuedEntry'
  echo 'import PiToolPolicy'
  echo 'import PermissionTranslation'
  echo 'import StockToolFields'
  echo 'import SnapshotIsolation'
  echo 'import SnapshotFreeze'
  echo 'import ApprovalRace'
  echo 'import WebApproval'
  echo 'import ApprovalProfile'
  echo 'import ApprovalSources'
  echo 'import ApprovalInFlight'
  echo 'import PiRestoreTools'
  echo 'import PiInvocation'
  echo 'import PiBatch'
  echo 'import ModelListing'
  echo 'import ApprovalLog'
  echo 'import ApprovalCheckpoint'
  echo 'import FilesCleanup'
  echo 'import Inference'
  echo 'import PiSessionAudit'
  echo 'import PiReplay'
  echo 'import WebPermissionCommand'
  echo 'import FileWatch'
  echo 'import WatchScope'
  echo 'import BytePreview'
  echo 'import ByteAccess'
  echo 'import WatchInvocation'
  echo 'import FileReport'
  echo 'import FileMutation'
  echo 'import FileWrite'
  echo 'import Escalation'
  echo 'import SessionRegistry'
  echo 'import JournalSeq'
  echo 'import PiOAuth'
  echo 'import PiOAuthTransport'
  echo 'import PiGrant'
  echo 'import PiRotation'
  echo 'import PiResponses'
  echo 'import PiBody'
  echo 'import PiStrictSchema'
  echo 'import PiTranscript'
  echo 'import PiJSONWire'
  echo 'import PiRequestTools'
  echo 'import PiPayloadHook'
  echo 'import PiBuiltinHooks'
  echo 'import PiAuthHeaders'
  echo 'import UploadIndex'
  echo 'import UploadStorage'
  echo 'import Interrupt'
  echo 'import Relay'
  echo 'import RelayReplay'
  echo 'import PiFinalArguments'
  echo 'import PiStreamFailure'
  echo 'import PiConnectionDisplay'
  echo 'import PiErrorDisplay'
  echo 'import SpillPreview'
  echo 'import ToolCompletion'
  echo 'import SearchBatch'
  echo 'import SearchResult'
  echo 'import WebEgress'
  echo 'import MarkdownExport'
  echo 'import PiBranchFile'
  echo 'import RecoveryKeys'
  echo 'import RestoreHeader'
  echo 'import ColdRestore'
  echo 'import ZipAttachments'
  echo 'import ToolScope'
  echo 'import Replies'
  echo 'import WebSearch'
  echo 'import Delegation'
  echo 'import ResumeStability'
  echo 'import RecoveryClaim'
  echo 'import ResultReadback'
  echo 'import ResultJournal'
  echo 'import ResultOwner'
  echo 'import DispatchReport'
  echo 'import DispatchSignals'
  echo 'import Approval'
  echo 'import ExecutorEntry'
  echo 'import Credentials'
  echo 'import StepAdmission'
  echo 'import SlotReferences'
  echo 'import BatchAdmission'
  echo 'import Waterfall'
  echo 'import ApprovalLifetime'
  echo 'import ApprovalBinding'
  echo 'import Checkpoint'
  echo 'import AuditQueue'
  awk '/^theorem / {print "#print axioms HarnessSecurity.Authorization." $2}' Authorization.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.NotificationTrace." $2}' NotificationTrace.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Downlink." $2}' Downlink.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.EventFeed." $2}' EventFeed.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.MuxAdmission." $2}' MuxAdmission.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.RawUpload." $2}' RawUpload.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ReceiptBinding." $2}' ReceiptBinding.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PromptHistory." $2}' PromptHistory.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PromptCheckpoint." $2}' PromptCheckpoint.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.LogScan." $2}' LogScan.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SignInExchange." $2}' SignInExchange.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SignInTransport." $2}' SignInTransport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SignInAccountUse." $2}' SignInAccountUse.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.GrantYaml." $2}' GrantYaml.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.GrantYamlDocument." $2}' GrantYamlDocument.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.GrantLogout." $2}' GrantLogout.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.AccountFlight." $2}' AccountFlight.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WriteCancel." $2}' WriteCancel.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ProcessExit." $2}' ProcessExit.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.FallbackRange." $2}' FallbackRange.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SystemdScope." $2}' SystemdScope.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.JobExit." $2}' JobExit.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PtyExit." $2}' PtyExit.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiCheckOutput." $2}' PiCheckOutput.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiPrint." $2}' PiPrint.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiAuthDiagnostic." $2}' PiAuthDiagnostic.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiMcpAuthority." $2}' PiMcpAuthority.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiMcpRedirect." $2}' PiMcpRedirect.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiMcpClientAuth." $2}' PiMcpClientAuth.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiMcpDiscovery." $2}' PiMcpDiscovery.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiMcpRecovery." $2}' PiMcpRecovery.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiMcpRefresh." $2}' PiMcpRefresh.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiMcpOAuthStore." $2}' PiMcpOAuthStore.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.TurnEvidence." $2}' TurnEvidence.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.AccountTasks." $2}' AccountTasks.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CatalogFlight." $2}' CatalogFlight.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.AccountWire." $2}' AccountWire.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PolicyCache." $2}' PolicyCache.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PolicyPersistence." $2}' PolicyPersistence.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PolicyPublication." $2}' PolicyPublication.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PolicyHistory." $2}' PolicyHistory.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PresetHistory." $2}' PresetHistory.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalProjection." $2}' ApprovalProjection.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.RestoredDispatch." $2}' RestoredDispatch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.StructuredCapture." $2}' StructuredCapture.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ChildSettlement." $2}' ChildSettlement.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.NoticeJournal." $2}' NoticeJournal.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.NoticeRecovery." $2}' NoticeRecovery.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.StoredMemo." $2}' StoredMemo.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ChildStart." $2}' ChildStart.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DelegationPreset." $2}' DelegationPreset.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ScopedRegistration." $2}' ScopedRegistration.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ScopeLineage." $2}' ScopeLineage.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PresetSwitch." $2}' PresetSwitch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.AccountUnary." $2}' AccountUnary.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Refusal." $2}' Refusal.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PolicyWarnings." $2}' PolicyWarnings.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.StockEvents." $2}' StockEvents.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.RecordEquality." $2}' RecordEquality.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CredentialRefresh." $2}' CredentialRefresh.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SecretFile." $2}' SecretFile.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CredentialRpc." $2}' CredentialRpc.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CredentialRefFile." $2}' CredentialRefFile.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CredentialRecordFile." $2}' CredentialRecordFile.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.RecordMutation." $2}' RecordMutation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.LaunchCredentials." $2}' LaunchCredentials.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.KeyAuthorization." $2}' KeyAuthorization.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SearchCredentialResult." $2}' SearchCredentialResult.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ColdRewrite." $2}' ColdRewrite.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ColdReopen." $2}' ColdReopen.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ShellLaunch." $2}' ShellLaunch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ShellProfiles." $2}' ShellProfiles.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WindowsGrant." $2}' WindowsGrant.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WindowsRunner." $2}' WindowsRunner.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WindowsNative." $2}' WindowsNative.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiNestedAudit." $2}' PiNestedAudit.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiNestedReceipt." $2}' PiNestedReceipt.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiResultPublication." $2}' PiResultPublication.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiStockWrite." $2}' PiStockWrite.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiWriteQueue." $2}' PiWriteQueue.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiStockRead." $2}' PiStockRead.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiExport." $2}' PiExport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiShare." $2}' PiShare.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiEditSplice." $2}' PiEditSplice.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiEditMatch." $2}' PiEditMatch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiShareTransport." $2}' PiShareTransport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.JournalRetry." $2}' JournalRetry.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SearchJournal." $2}' SearchJournal.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.AccountWatch." $2}' AccountWatch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.AccountIdentity." $2}' AccountIdentity.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.AccountRoute." $2}' AccountRoute.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.GatewayCancel." $2}' GatewayCancel.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.GatewayApply." $2}' GatewayApply.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DescriptorRegistry." $2}' DescriptorRegistry.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.HttpRouting." $2}' HttpRouting.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.HostAdmission." $2}' HostAdmission.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiSessionAudit." $2}' PiSessionAudit.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiDeepSeek." $2}' PiDeepSeek.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiRedirect." $2}' PiRedirect.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiExtensions." $2}' PiExtensions.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiTrust." $2}' PiTrust.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiTrustStore." $2}' PiTrustStore.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiTrustCache." $2}' PiTrustCache.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiPromptFiles." $2}' PiPromptFiles.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiPromptRequest." $2}' PiPromptRequest.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiPromptReplay." $2}' PiPromptReplay.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiPendingTools." $2}' PiPendingTools.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiToolSearchAuthority." $2}' PiToolSearchAuthority.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiQueuedEntry." $2}' PiQueuedEntry.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiToolPolicy." $2}' PiToolPolicy.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SnapshotFreeze." $2}' SnapshotFreeze.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SnapshotIsolation." $2}' SnapshotIsolation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.StockToolFields." $2}' StockToolFields.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PermissionTranslation." $2}' PermissionTranslation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalInFlight." $2}' ApprovalInFlight.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalSources." $2}' ApprovalSources.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalProfile." $2}' ApprovalProfile.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WebApproval." $2}' WebApproval.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalRace." $2}' ApprovalRace.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiRestoreTools." $2}' PiRestoreTools.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiInvocation." $2}' PiInvocation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiBatch." $2}' PiBatch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.FilesTransport." $2}' FilesTransport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.FilesCleanup." $2}' FilesCleanup.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Inference." $2}' Inference.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ModelListing." $2}' ModelListing.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiReplay." $2}' PiReplay.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WebPermissionCommand." $2}' WebPermissionCommand.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.FileWatch." $2}' FileWatch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WatchScope." $2}' WatchScope.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.BytePreview." $2}' BytePreview.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ByteAccess." $2}' ByteAccess.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WatchInvocation." $2}' WatchInvocation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.FileReport." $2}' FileReport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.FileMutation." $2}' FileMutation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.FileWrite." $2}' FileWrite.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Escalation." $2}' Escalation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SessionRegistry." $2}' SessionRegistry.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.JournalSeq." $2}' JournalSeq.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiOAuth." $2}' PiOAuth.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiOAuthTransport." $2}' PiOAuthTransport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiGrant." $2}' PiGrant.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiRotation." $2}' PiRotation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiResponses." $2}' PiResponses.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiBody.Value." $2}' PiBodyValue.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiBody." $2}' PiBodyHelpers.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiTranscript." $2}' PiTranscript.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiStrictSchema." $2}' PiStrictSchema.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiBody." $2}' PiBody.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiJSONNumber." $2}' PiJSONNumber.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiJSONWire." $2}' PiJSONWire.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiRequestTools." $2}' PiRequestTools.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiPayloadHook." $2}' PiPayloadHook.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiBuiltinHooks." $2}' PiBuiltinHooks.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiAuthHeaders." $2}' PiAuthHeaders.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiErrorDisplay." $2}' PiErrorDisplay.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiConnectionDisplay." $2}' PiConnectionDisplay.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiStreamFailure." $2}' PiStreamFailure.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiFinalArguments." $2}' PiFinalArguments.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.UploadIndex." $2}' UploadIndex.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.UploadStorage." $2}' UploadStorage.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.RelayReplay." $2}' RelayReplay.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Relay." $2}' Relay.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Interrupt." $2}' Interrupt.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SpillCleanup." $2}' SpillCleanup.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SpillStorage." $2}' SpillStorage.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SpillPreview." $2}' SpillPreview.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ToolCompletion." $2}' ToolCompletion.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SearchBatch." $2}' SearchBatch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SearchResult." $2}' SearchResult.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WebEgress." $2}' WebEgress.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity." $2}' Proofs.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Remote." $2}' Remote.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ZipAttachments." $2}' ZipAttachments.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiBranchFile." $2}' PiBranchFile.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalCheckpoint." $2}' ApprovalCheckpoint.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalLog." $2}' ApprovalLog.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.RecoveryKeys." $2}' RecoveryKeys.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.RestoreHeader." $2}' RestoreHeader.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiCompactionFailure." $2}' PiCompactionFailure.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiCheckpointEvent." $2}' PiCheckpointEvent.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiSessionWrite." $2}' PiSessionWrite.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiSummaryRequest." $2}' PiSummaryRequest.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiCompactionTrigger." $2}' PiCompactionTrigger.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiContextSecrecy." $2}' PiContextSecrecy.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiDiskRecovery." $2}' PiDiskRecovery.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiContextProjection." $2}' PiContextProjection.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WriterPublication." $2}' WriterPublication.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SdkJournal." $2}' SdkJournal.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.JournalRoute." $2}' JournalRoute.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CordisClientCall." $2}' CordisClientCall.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CordisInvoke." $2}' CordisInvoke.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CordisJson." $2}' CordisJson.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.CordisGateway." $2}' CordisGateway.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.HostPanel." $2}' HostPanel.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.HostSettlement." $2}' HostSettlement.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.HostApproval." $2}' HostApproval.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DynamicTools." $2}' DynamicTools.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshLiveApproval." $2}' DshLiveApproval.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshSdkDispatch." $2}' DshSdkDispatch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshSdkEvents." $2}' DshSdkEvents.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshBlockAssembly." $2}' DshBlockAssembly.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshReplayWriter." $2}' DshReplayWriter.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshReplayEnvelope." $2}' DshReplayEnvelope.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshThinkingPrefix." $2}' DshThinkingPrefix.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshResponsesOptions." $2}' DshResponsesOptions.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DshResponsesImages." $2}' DshResponsesImages.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.PiImageContext." $2}' PiImageContext.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ImageRequest." $2}' ImageRequest.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ImageOffload." $2}' ImageOffload.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SurfaceRewrite." $2}' SurfaceRewrite.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ToolRecord." $2}' ToolRecord.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SeedEvent." $2}' SeedEvent.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ColdRestore." $2}' ColdRestore.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Fork." $2}' Fork.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ZipExport." $2}' ZipExport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.MarkdownExport." $2}' MarkdownExport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ToolScope." $2}' ToolScope.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Replies." $2}' Replies.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.WebSearch." $2}' WebSearch.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Delegation." $2}' Delegation.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SettingsNotice." $2}' SettingsNotice.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SettingsView." $2}' SettingsView.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DefaultPreset." $2}' DefaultPreset.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Presets." $2}' Presets.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Resolution." $2}' ResourceResolution.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ResumeStability." $2}' ResumeStability.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.RecoveryClaim." $2}' RecoveryClaim.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ResultReadback." $2}' ResultReadback.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ResultJournal." $2}' ResultJournal.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ResultOwner." $2}' ResultOwner.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DispatchReport." $2}' DispatchReport.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.DispatchSignals." $2}' DispatchSignals.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Approval." $2}' Approval.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ExecutorEntry." $2}' ExecutorEntry.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Credentials." $2}' Credentials.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.StepAdmission." $2}' StepAdmission.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.SlotReferences." $2}' SlotReferences.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.BatchAdmission." $2}' BatchAdmission.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Waterfall." $2}' Waterfall.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalLifetime." $2}' ApprovalLifetime.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.ApprovalBinding." $2}' ApprovalBinding.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Checkpoint." $2}' Checkpoint.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.AuditQueue." $2}' AuditQueue.lean
} > Audit.lean
if ! lean -j 1 Audit.lean > audit.log; then
  cat audit.log >&2
  exit 1
fi
cat audit.log
if grep -Eq 'sorryAx|^.*error:' audit.log; then exit 1; fi
