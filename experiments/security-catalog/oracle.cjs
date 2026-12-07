// Serialize only the finite fixture types used by the offline Lean checks.
// Expected outputs always come from the pinned source methods.
const fs = require("node:fs");
const path = require("node:path");

function literal(v) {
  if (typeof v === "string" && !/[\u0000-\u001f]/u.test(v)) return JSON.stringify(v);
  if (typeof v === "boolean" || Number.isSafeInteger(v)) return String(v);
  if (Array.isArray(v)) return "#[" + v.map(literal).join(", ") + "]";
  throw new TypeError("Unsupported Lean fixture value");
}

function expr(name, ...args) {
  return name + " " + args.map(literal).join(" ");
}

function oracle(out, name, module = "Remote", definitions = []) {
  const checks = [];
  return {
    observe(term, value) {
      checks.push("#guard (" + term + ") == " + literal(value));
    },
    write() {
      if (!checks.length) throw Error("No observations for " + name);
      const namespaces = ["PiStockSession","TrajectoryResultOrigin","BatchEditDisplay","ApprovalDisplay","ApprovedEdit","FederationRejection","FederationTokenCache","PiFederation","ApprovedWrite","WriteCancel","AccountTasks","CatalogFlight","AccountFlight","GrantLogout","GrantYamlDocument","GrantYaml","SignInAccountUse","SignInTransport","DispatchSignals","PiCompactionFailure","PiCheckpointEvent","PiSessionWrite","PiSummaryRequest","PiCompactionTrigger","PiContextSecrecy","PiDiskRecovery","PiContextProjection","WriterPublication","SdkJournal","JournalRoute","CordisClientCall","CordisInvoke","CordisGateway","HostPanel","HostSettlement","HostApproval","DynamicTools","DshLiveApproval","DshSdkDispatch","DshSdkEvents","DshBlockAssembly","DshReplayWriter","DshReplayEnvelope","DshThinkingPrefix","DshResponsesOptions","DshResponsesImages","PiImageContext","ImageRequest","ImageOffload","SurfaceRewrite","RelayReplay","Relay","Interrupt","UploadStorage","UploadIndex","PiFinalArguments","PiStreamFailure","PiConnectionDisplay","PiErrorDisplay","PiAuthHeaders","PiBuiltinHooks","PiPayloadHook","PiRequestTools","RecordMutation","CredentialRecordFile","CredentialRefFile","PiPromptReplay","PiPromptRequest","PiPromptFiles","PiTrustCache","PiTrustStore","StoredMemo","KeyAuthorization","LaunchCredentials","ByteAccess","BytePreview","WatchInvocation","WatchScope","FileWatch","FileReport","FileMutation","FileWrite","ExecutorEntry","PiStrictSchema","PiTranscript","PiJSONWire","PiBodyHelpers","PiBody","PiResponses","PiRotation","PiGrant","PiOAuthTransport","PresetSwitch","ScopeLineage","ScopedRegistration","DelegationPreset","ChildStart","PolicyPersistence","PolicyCache","AccountUnary","AccountWire","AccountWatch","AccountIdentity","AccountRoute","LogScan","PromptCheckpoint","PromptHistory","ReceiptBinding","RawUpload","GatewayCancel","GatewayApply","DescriptorRegistry","RecoveryKeys","SlotReferences","BatchAdmissionFixtures","Waterfall","ApprovalLifetime","PiRedirect","PiDeepSeek","PiExtensions","PiTrust","ApprovalCheckpoint","ApprovalLog","FilesCleanup","FilesTransport","Inference","ModelListing","PiBatch","PiInvocation","NotificationTrace","EventFeed","MuxAdmission","HttpRouting","HostAdmission","PiSessionAudit","PiReplay","WebPermissionCommand","Escalation","SessionRegistry","JournalSeq","PiOAuth","WebEgress","StepAdmission","ApprovalBinding","Checkpoint","Approval","Credentials","AuditQueue","WebSearch","Replies","ToolScope","MarkdownExport","ZipExport","ZipAttachments"].includes(module) ? "HarnessSecurity Pure" : "HarnessSecurity HarnessSecurity.Remote Pure";
      const header = "import "+module+"\nopen "+namespaces+"\nset_option linter.unusedVariables false\n";
      fs.writeFileSync(path.join(out,name + ".lean"),header + definitions.concat(checks).join("\n") + "\n");
      return checks.length;
    }
  };
}

module.exports = {literal,expr,oracle};
