module

public import IsospectralG3.Tables

/-!
# Running the search on the double cover
-/

@[expose] public section

namespace IsospectralG3

set_option maxRecDepth 100000

/-- Elements with `|trace| < 10` and twice the squared norm at most `1568` fix no sheet. -/
theorem searchD : node tabDx tabDy tabDz 100 1568 60 one (List.range 96) = true := by
  decide +kernel

end IsospectralG3
