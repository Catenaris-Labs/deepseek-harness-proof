module.exports = function compactionSource(compiler,pi){
  const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,pi);
  const {api} = require("./pi-session-source.cjs")(compiler,pi);
  const core = p=>file("coding-agent/src/core/"+p+".ts");
  function exportsOf(tree,names,env={}){return load(declarations(tree,names),"({"+names.join(",")+"})",env);}
  const {convertToLlm} = exportsOf(core("messages"),["COMPACTION_SUMMARY_PREFIX","COMPACTION_SUMMARY_SUFFIX",
    "BRANCH_SUMMARY_PREFIX","BRANCH_SUMMARY_SUFFIX","bashTruncationNote","bashExecutionToText","convertToLlm"]);
  const {contentText} = exportsOf(file("ai/src/utils/text.ts"),["contentText"]);
  const transcript=exportsOf(file("ai/src/utils/transcript.ts"),["isSystemMessage","getCurrentTools","getCurrentSystemMessage"],{contentText});
  const ops=exportsOf(core("compaction/utils"),["createFileOps","addFileOp","extractFileOpsFromMessage"]);
  const comp=exportsOf(core("compaction/compaction"),["ESTIMATED_IMAGE_CHARS","estimateTextAndImageContentChars",
    "estimateTokens","shouldCompact","isCutPointMessage","isTurnStartMessage","isTurnStartEntry","findValidCutPoints","findTurnStartIndex",
    "findCutPoint","isProjectedTurnStart","findProjectedTurnStartIndex","findProjectedCutPoint","calculateContextTokens",
    "getAssistantUsage","getLastAssistantUsageInfo","estimateContextTokens","estimateProjectedContextTokens",
    "extractFileOperations","getMessagesFromProjectedEntryForCompaction","prepareCompaction"],{...api,...transcript,...ops});
  return {file,methods,api,core,exportsOf,convertToLlm,contentText,comp,transcript};
};
