import Unit5
namespace SdkCertificate
open Unit5
def expected (p : Placement) (first : Model.ApprovalSlot) (a b : Plan) (sched : ReplySchedule) :=
  semantics ⟨p,first,a,b,sched⟩
end SdkCertificate
