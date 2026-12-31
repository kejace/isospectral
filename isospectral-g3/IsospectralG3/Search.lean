module

public import IsospectralG3.Tables

/-!
# Running the search
-/

@[expose] public section

namespace IsospectralG3

set_option maxRecDepth 100000

theorem searchA : node tabAx tabAy tabAz 5 48 40 one (List.range 48) = true := by decide +kernel
theorem searchE : node tabEx tabEy tabEz 5 48 40 one (List.range 48) = true := by decide +kernel

end IsospectralG3
