import CooksonHills.Bridge
import OAI.NumberTheory.PiExponent.Main

namespace FlintCooksonHills

theorem cookson_hills_series_converges :
    Summable (fun n : ℕ =>
      1 / ((((n + 1) : ℝ) ^ 3) * Real.cos (n + 1) ^ 2)) :=
  CooksonHills.summable_of_flint OAI.PiExponent.flint_hills_summable

end FlintCooksonHills
