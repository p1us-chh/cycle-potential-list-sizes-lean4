module

public import ScanFarey.Defs
public import ScanWindow.Defs

@[expose] public section

namespace ScanStair

/-- One extra unit for each distinct prime divisor. -/
def budget (n : ℕ) : ℕ := n + n.primeFactors.card

end ScanStair
