import Kakeya.Bridge
import OAI.MeasureTheory.Kakeya.Main

/-! Applies OpenAI’s Kakeya theorem to the Qedmarket 1904 statement.
The upstream development is from openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6.
-/

theorem Kakeya.kakeya_set_conjecture (n : ℕ) (hn : n > 0) :
    Kakeya.KakeyaSetConjectureDim n :=
  KakeyaPort.dimension_from_centered OAI.MeasureTheory.Kakeya.kakeya n hn

#print axioms Kakeya.kakeya_set_conjecture
