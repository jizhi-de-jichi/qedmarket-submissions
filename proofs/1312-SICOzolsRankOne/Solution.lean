import ProjectorBridge
import RankOne

namespace OpenQuantumProblem23

theorem sicPOVMs : ∀ d : ℕ, 1 ≤ d → HasSICPOVM d := by
  intro d hd
  obtain ⟨P, hP, hTrace⟩ := SIC.exists_SIC d hd
  exact SIC.hasSICPOVM_of_projectors d P hP hTrace

theorem hasSICPOVM_56 : HasSICPOVM 56 := sicPOVMs 56 (by decide)

theorem hasSICPOVM_58 : HasSICPOVM 58 := sicPOVMs 58 (by decide)

theorem hasSICPOVM_59 : HasSICPOVM 59 := sicPOVMs 59 (by decide)

theorem hasSICPOVM_60 : HasSICPOVM 60 := sicPOVMs 60 (by decide)

theorem hasSICPOVM_64 : HasSICPOVM 64 := sicPOVMs 64 (by decide)

theorem hasSICPOVM_68 : HasSICPOVM 68 := sicPOVMs 68 (by decide)

theorem hasSICPOVM_69 : HasSICPOVM 69 := sicPOVMs 69 (by decide)

theorem hasSICPOVM_70 : HasSICPOVM 70 := sicPOVMs 70 (by decide)

theorem hasSICPOVM_71 : HasSICPOVM 71 := sicPOVMs 71 (by decide)

theorem hasSICPOVM_72 : HasSICPOVM 72 := sicPOVMs 72 (by decide)

theorem hasSICPOVM_75 : HasSICPOVM 75 := sicPOVMs 75 (by decide)

end OpenQuantumProblem23
