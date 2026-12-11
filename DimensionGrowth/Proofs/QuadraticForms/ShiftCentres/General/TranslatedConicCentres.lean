/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.ConicCentreProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A bounded integral translate of the affine twisted cubic misses a
smooth plane conic at every geometric parameter. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def twistedCentreTail {R : Type*} [CommRing R] (a : Vec R 3) (t : R) : Vec R 3 :=
  fun i ↦ t ^ (i.val + 1) + a i

private theorem framedConic_chart {k : Type} [Field k] (J : Vec k 3 →ₗ[k] Vec k 4)
    (G : Poly k 3) (hom : G.IsHomogeneous 2) (irr : Irreducible G) :
    let S := {z : Vec k 3 | eval z G = 0 ∧ J z 0 = 1}
    complexity S (3+2+1) ∧ dimAtMost S 1 := by
  let l := (LinearMap.proj (R := k) (φ := fun _ : Fin 4 ↦ k) 0).comp J
  let L := functionalPolynomial l - 1
  have value (z : Vec k 3) : eval z L = J z 0 - 1 := by
    rw [show L = functionalPolynomial l - 1 from rfl,map_sub,eval_functionalPolynomial,map_one]; rfl
  have degree : L.totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le (functionalPolynomial_hom l).totalDegree_le (by simp))
  have nz : L ≠ 0 := by
    intro h
    have atZero := value 0
    simp [h] at atZero
  let S := {z : Vec k 3 | eval z G = 0 ∧ J z 0 = 1}
  let U : Chart k 3 := ⟨[G,L],[]⟩
  have carrier : S = U.carrier := by ext z; simp [S,U,Chart.carrier,value,sub_eq_zero]
  constructor
  · rw [show {z : Vec k 3 | eval z G = 0 ∧ J z 0 = 1} = U.carrier from carrier]
    apply Chart.complexity_carrier
    refine ⟨by simp [U],?_⟩
    intro f hf
    rcases (show f = G ∨ f = L by simpa [U] using hf) with rfl | rfl
    · exact hom.totalDegree_le
    · exact degree.trans (by decide)
  · rcases S.eq_empty_or_nonempty with empty | nonempty
    · exact Or.inl empty
    have proper : ¬ G ∣ L := fun h ↦ by
      have two := (totalDegree_le_of_dvd_of_isDomain h nz).trans degree
      rw [hom.totalDegree irr.ne_zero] at two
      contradiction
    obtain ⟨d,dim,le⟩ := properIntersection_dimension G L irr proper S nonempty
      (fun _ hz ↦ hz.1) (fun z hz ↦ (value z).trans (sub_eq_zero.mpr hz.2))
    exact Or.inr ⟨d,dim,by omega⟩

/-- The grid size is chosen before the field, plane and quadratic.  For
the chosen translation the avoidance holds over the algebraic closure,
including conics with no rational points. -/
theorem translatedTwistedCubic_avoids_conic :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (y : Vec k 4) (Q : Poly k 4), y ≠ 0 → Q.IsHomogeneous 2 →
      (∀ z : Vec k 4, dot y z = 0 → eval z Q = 0 → z ≠ 0 →
        LinearIndependent k ![y,gradientAt Q z]) →
      ∃ a : Fin 3 → Fin (b+1), ∀ t : k,
        let e := conicCentre (twistedCentreTail (fun i ↦ ((a i).val : k)) t)
        ¬ (dot y e = 0 ∧ eval e Q = 0) := by
  obtain ⟨D,bound⟩ := parametrizedImage_complexity 3 1 3 (3+2+1) 3
  refine ⟨D*D,?_⟩
  intro k _ _ _ y Q ny hom regular
  obtain ⟨J,_,frame,irr⟩ := smoothPlaneConic_exists_frame y ny Q hom regular
  let G := linearPullback J Q
  let S := {z : Vec k 3 | eval z G = 0 ∧ J z 0 = 1}
  obtain ⟨complexS,dimS⟩ := framedConic_chart J G (homogeneous_linearPullback J hom) irr
  let l (i : Fin 3) := (LinearMap.proj (R := k) (φ := fun _ : Fin 4 ↦ k) i.succ).comp J
  let p (i : Fin 3) : Poly k (3+1) :=
    rename (Fin.castAdd 1) (functionalPolynomial (l i)) - X (Fin.natAdd 3 (0 : Fin 1)) ^ (i.val+1)
  let T := parametrizedImage S p
  have degree (i : Fin 3) : (p i).totalDegree ≤ 3 := by
    apply (totalDegree_sub ..).trans
    apply max_le ((totalDegree_rename_le ..).trans ((functionalPolynomial_hom (l i)).totalDegree_le.trans (by decide)))
    rw [totalDegree_X_pow]
    omega
  have dimT : dimAtMost T 2 := by
    apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension S p).trans (by
      have h := add_le_add_left (affineDim_le_of_dimAtMost (d := 1) dimS) (1 : WithBot ℕ∞)
      exact h.trans_eq (by norm_num))
  obtain ⟨P,nP,dP,van⟩ := bounded_equation_of_dim_lt T (bound k S p complexS degree) dimT (by decide)
  obtain ⟨a,ha⟩ := boundedPolynomialValue P nP dP
  refine ⟨a,?_⟩
  intro t e hit
  obtain ⟨z,jz⟩ := frame.ge (show e ∈ LinearMap.ker (dotProductEquiv k _ y) from hit.1)
  have zS : z ∈ S := ⟨(eval_linearPullback J z Q).trans (jz.symm ▸ hit.2), congrFun jz 0⟩
  apply ha (van _ ⟨z,zS,![t],?_⟩)
  funext i
  simp only [p,map_sub,eval_rename,map_pow,eval_X,Fin.append_right,Matrix.cons_val_zero,
    show Fin.append z ![t] ∘ Fin.castAdd 1 = z from funext fun _ ↦ Fin.append_left ..,
    eval_functionalPolynomial]
  change J z i.succ - t ^ (i.val+1) = _
  rw [jz]
  change t ^ (i.val+1) + _ - _ = _
  abel

end DimensionGrowth
