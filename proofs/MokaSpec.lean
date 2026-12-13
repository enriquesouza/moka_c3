import MokaSpec.Emit
import MokaSpec.Policies
import MokaSpec.EngineState
namespace MokaSpec
def allGenerated : List (String × String) :=
  MokaSpec.Policies.generated ++ MokaSpec.EngineState.generated
end MokaSpec
