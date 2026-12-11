/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGroundSpace

/-! The six-variable specializations used by the six-variable regular-pencil count. -/

public noncomputable section
open Module Matrix MvPolynomial
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k]

/-- The two positive normal projection dimensions are excluded respectively
by a member of rank at least three and an invertible member of rank six. -/
theorem model_unique [NeZero (2:k)] (P : Pencil k 6) (reg : P.regular) (minimum : P.minRank 3)
    (U : Submodule k (Vec k 6 × Vec k 2)) (large : 6≤finrank k U)
    (van : ∀ z∈U,quad (P.matrix z.2) z.1+dot (fun i ↦ eval z.2 (P.b i)) z.1+eval z.2 P.C=0) :
    U=(LinearMap.snd k (Vec k 6) (Vec k 2)).ker :=
  RegularPencil.model_unique (by decide) P reg minimum U large van

/-- In eight original coordinates use the actual geometric presentation
to identify every maximal contained linear space. -/
theorem containedSpace [NeZero (2:k)] (F : Poly k 8) (P : Pencil k 6)
    (model : P.hasModel F) (minimum : P.minRank 3) (reg : P.regular) :
    ∃ S : Submodule k (Vec k 8),finrank k S=6 ∧ (∀ x∈S,eval x F=0) ∧
      ∀ U : Submodule k (Vec k 8),6≤finrank k U → (∀ x∈U,eval x F=0) → U=S :=
  RegularPencil.containedSpace (by decide) F P model minimum reg

theorem groundSpace [IsGalois k (Alg k)] [NeZero (2:k)] (F : Poly k 8) (P : Pencil (Alg k) 6)
    (model : P.hasModel (geometric F)) (minimum : P.minRank 3) (reg : P.regular) :
    ∃ S : Submodule k (Vec k 8),finrank k S=6 ∧ (∀ x∈baseSpace S,eval x (geometric F)=0) ∧
      ∀ U : Submodule (Alg k) (Vec (Alg k) 8),6≤finrank (Alg k) U → (∀ x∈U,eval x (geometric F)=0) → U=baseSpace S :=
  RegularPencil.groundSpace (by decide) F P model minimum reg

end DimensionGrowth.SixRegular
