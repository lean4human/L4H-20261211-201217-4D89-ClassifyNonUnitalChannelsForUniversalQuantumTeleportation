import Mathlib

open Matrix
open scoped BigOperators Kronecker

abbrev TeleportationChannelClassification.QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev TeleportationChannelClassification.TwoQubitMatrix :=
  Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- The Schmidt-form input vector, with Alice as the first tensor factor. -/
noncomputable def TeleportationChannelClassification.psi (a : ℝ) (p : Fin 2 × Fin 2) : ℂ :=
  if p = (0, 0) then (Real.sqrt a : ℂ)
  else if p = (1, 1) then (Real.sqrt (1 - a) : ℂ)
  else 0

noncomputable def TeleportationChannelClassification.initial (a : ℝ) : TeleportationChannelClassification.TwoQubitMatrix :=
  Matrix.vecMulVec (TeleportationChannelClassification.psi a) (star (TeleportationChannelClassification.psi a))

def TeleportationChannelClassification.IsKrausChannel {m : ℕ}
    (K : Fin m → TeleportationChannelClassification.QubitMatrix) : Prop :=
  ∑ k, (K k)ᴴ * K k = 1

def TeleportationChannelClassification.NonUnital {m : ℕ}
    (K : Fin m → TeleportationChannelClassification.QubitMatrix) : Prop :=
  ∑ k, K k * (K k)ᴴ ≠ 1

/-- The shared output after the channel acts on Bob's qubit. -/
noncomputable def TeleportationChannelClassification.out {m : ℕ} (a : ℝ)
    (K : Fin m → TeleportationChannelClassification.QubitMatrix) : TeleportationChannelClassification.TwoQubitMatrix :=
  let L : Fin m → TeleportationChannelClassification.TwoQubitMatrix :=
    fun k => (1 : TeleportationChannelClassification.QubitMatrix) ⊗ₖ K k
  ∑ k, L k * TeleportationChannelClassification.initial a * (L k)ᴴ

/-- The Pauli matrices in the order X, Y, Z. -/
noncomputable def TeleportationChannelClassification.pauli (i : Fin 3) : TeleportationChannelClassification.QubitMatrix :=
  let X : TeleportationChannelClassification.QubitMatrix := !![0, 1; 1, 0]
  let Z : TeleportationChannelClassification.QubitMatrix := !![1, 0; 0, -1]
  ![X, Complex.I • (X * Z), Z] i

noncomputable def TeleportationChannelClassification.corr (ρ : TeleportationChannelClassification.TwoQubitMatrix)
    (i j : Fin 3) : ℝ :=
  (Matrix.trace (ρ * (TeleportationChannelClassification.pauli i ⊗ₖ TeleportationChannelClassification.pauli j))).re

/-- The paper's usefulness and universality criterion in a local unitary frame. -/
def TeleportationChannelClassification.UsefulUQT (ρ : TeleportationChannelClassification.TwoQubitMatrix) : Prop :=
  ∃ (U V : TeleportationChannelClassification.QubitMatrix) (t : ℝ),
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ (1 / 3 : ℝ) < t ∧
      TeleportationChannelClassification.corr ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) =
        fun i j => if i = j then -t else 0

noncomputable def TeleportationChannelClassification.applyChannel {m : ℕ}
    (K : Fin m → TeleportationChannelClassification.QubitMatrix)
    (A : TeleportationChannelClassification.QubitMatrix) :
    TeleportationChannelClassification.QubitMatrix :=
  ∑ k, K k * A * (K k)ᴴ

noncomputable def TeleportationChannelClassification.blochCoordinate
    (A : TeleportationChannelClassification.QubitMatrix) (i : Fin 3) : ℝ :=
  (Matrix.trace (A * TeleportationChannelClassification.pauli i)).re / 2

noncomputable def TeleportationChannelClassification.channelMatrix {m : ℕ}
    (a : ℝ) (K : Fin m → TeleportationChannelClassification.QubitMatrix) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let c := 2 * Real.sqrt (a * (1 - a))
  let r := 2 * a - 1
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    TeleportationChannelClassification.blochCoordinate
      (TeleportationChannelClassification.applyChannel K
        (TeleportationChannelClassification.pauli j)) i
  let b : Fin 3 → ℝ := fun i =>
    TeleportationChannelClassification.blochCoordinate
      (TeleportationChannelClassification.applyChannel K 1) i
  fun i j => ![c * M i 0, c * M i 1, M i 2 + r * b i] j

def wishpool_target_prop : Prop :=
  ∀ a : ℝ, (1 / 2 : ℝ) < a → a < 1 →
    ∀ (m : ℕ) (K : Fin m → TeleportationChannelClassification.QubitMatrix),
      TeleportationChannelClassification.IsKrausChannel K →
      TeleportationChannelClassification.NonUnital K →
      let Q := TeleportationChannelClassification.channelMatrix a K
      let G := Q.transpose * Q
      TeleportationChannelClassification.UsefulUQT
          (TeleportationChannelClassification.out a K) ↔
        G = G 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
          (1 / 9 : ℝ) < G 0 0 ∧ 0 < Q.det
