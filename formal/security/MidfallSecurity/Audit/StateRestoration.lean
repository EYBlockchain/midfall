import MidfallSecurity.Audit.Tool
import ArkLib.Interaction.Oracle.Security.StateRestorationResources
import ArkLib.Interaction.Oracle.Security.StateRestorationCoins

/-!
# Audit: ArkLib's state-restoration knowledge soundness (interaction layer)

Prints, for the state-restoration knowledge-soundness theorems under `ArkLib/Interaction`: full
name, module and line, axioms, statement. Then scans `ArkLib.Interaction` for a direct `sorryAx`.

Classic file on purpose (see `Tool.lean`). Results: docs/security/research/P1-…, §3.
-/

#audit stateRestoration_knowledge_soundness stateRestoration_oracle_knowledge_soundness
#audit stateRestoration_knowledge_soundness_privateCoins
#audit stateRestoration_oracle_knowledge_soundness_privateCoins
#audit stateRestoration_oracle_knowledge_soundness_nonuniform
#sorryScan ArkLib.Interaction
