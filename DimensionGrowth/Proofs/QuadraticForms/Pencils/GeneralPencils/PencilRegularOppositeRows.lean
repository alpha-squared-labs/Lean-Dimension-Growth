/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDisplacementRankStrata
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilSplitModelExtension
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingleTransform
public import DimensionGrowth.Statements.FiniteModels
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The regular-pencil rank table over the algebraic closure of the residue field.
Together with the single transform it reduces `Claim.pencilRows` to its singular centres. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.Pencil

/-- The opposite-scalar clause of `Claim.pencilRows` on the original finite-field
presentation, with geometric rank strata in every ambient dimension m+2. -/
theorem regularOppositeRankStrata {k : Type} [Field k] [Fintype k] {m : ℕ} (size : 5≤m)
    (char : 3<ringChar k) (P : Pencil k m) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (reg : P.regular) (rank : ∀ x : Vec (Alg k) 2, x≠0 → 3≤(x 0 • P.M₀.map (algebraMap k (Alg k))+
      x 1 • P.M₁.map (algebraMap k (Alg k))).rank)
    (model : ∀ x,eval x F=quad (P.matrix (back x)) (front x)+
      dot (fun i ↦ eval (back x) (P.b i)) (front x)+eval (back x) P.C) (j : ℕ) :
    codimAtLeast {h | h≠0 ∧ (hessian (geometric F) h).rank=j} (if Even j then 9-2*j else 7-2*j) := by
  let ι := algebraMap k (Alg k)
  let Q := P.mapCoefficients ι
  let E := splitEndpointCoordinates (Alg k) m 2
  have card : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have nz (i : ℕ) (pos : 0 < i) (small : i ≤ 3) : (i:k)≠0 := fun z ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp z))
  have two : (2:k)≠0 := nz 2 (by decide) (by decide)
  have three : (3:k)≠0 := nz 3 (by decide) (by decide)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr two⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr three⟩
  have bound := Q.oppositeRankStrata size (hom.map ι) E.toLinearMap E.surjective
    (P.splitModel_baseChange card hom model ι) rank (P.regular_mapCoefficients reg ι) j
  simpa only [geometric,ι,LinearEquiv.coe_toLinearMap,map_ne_zero_iff _ E.injective] using bound

/-- The two-scalar term over singular centres, including the origin, with
both original endpoint masks. Its constants precede the choice of field and pencil. -/
@[expose] def SingularCentreRows : Prop := by
  classical
  exact ∀ m ≥ 7, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ),
    ψ ≠ 1 → geoForm 3 F → P.regular →
    (∀ x : Vec (Alg k) 2, x ≠ 0 → 3 ≤ (x 0 • P.M₀.map (algebraMap k (Alg k)) +
      x 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
    (∀ x, eval x F = quad (P.matrix (back x)) (front x) +
      dot (fun i ↦ eval (back x) (P.b i)) (front x) + eval (back x) P.C) →
    let S := {x : Vec k (m+2) | (P.matrix (back x)).det ≠ 0}
    let singularPart := fun (h x : Vec k (m+2)) (a r : k) ↦
      a*r*(a+r) ≠ 0 ∧ (P.matrix (back (x+(r/(a+r)) • h))).det = 0
    fitsFifth (fun z ↦ if front z = 0 then 0 else scalarPiece ψ F S singularPart (front z) (back z)) C b

theorem pencilRows_of_singularCentreRows (singular : SingularCentreRows) : Claim.pencilRows := by
  classical
  intro m hm
  obtain ⟨C,b,p₀,estimate⟩ := singular m hm
  refine ⟨max C 1,b,max p₀ 3,?_⟩
  intro k _ _ char P F ψ nt geo reg rank model
  have large : 3<ringChar k := (le_max_right _ _).trans_lt char
  refine ⟨(estimate k ((le_max_left _ _).trans_lt char) P F ψ nt geo reg rank model).monoConstant
    (le_max_left _ _),P.regularOppositeRankStrata (by omega) large geo.1 reg rank model,?_⟩
  intro l
  apply (P.regularSingleTransform F model ψ nt (by omega) l).trans
  exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _)

end DimensionGrowth.Pencil
