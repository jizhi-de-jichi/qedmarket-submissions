import Mathlib
namespace OeisA3625
def A (p : ℕ) : Prop := p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)
end OeisA3625
namespace OeisA79727
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * k) k) ^ 3
end OeisA79727
