/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The effective quotient of an actual residue cubic. The equality
is an identity of polynomials over the residue field, so it persists
over its algebraic closure and every finite extension. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n s : ℕ}

/-- The vanishing of a cubic's first polar in a direction makes its
value constant along that direction in characteristics different from two
and three. Euler's identity recovers the value from the gradient. -/
theorem cubic_eval_add_vertex [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n}
    (hom : F.IsHomogeneous 3) {v : Vec k n} (zero : v ∈ vertex F) (x : Vec k n) :
    eval (x+v) F = eval x F := by
  have polarZero : polar F v=0 := zero
  have matrix : hessian F v=0 := by
    rw [←cubicHessianMap_apply hom]
    change quadricHessian k n (polar F v)=0
    rw [polarZero,map_zero]
  have atV := cubicHessian_mul_self hom v
  rw [matrix,zero_mulVec] at atV
  have grad : gradientAt F v=0 := (smul_eq_zero.mp atV.symm).resolve_left (NeZero.ne (2:k))
  have translated : gradientAt F (x+v)=gradientAt F x := by
    rw [cubicGradient_add hom,cubicHessian_mul_swap hom,matrix,zero_mulVec,grad,add_zero,add_zero]
  have orthog : v ⬝ᵥ gradientAt F x=0 :=
    (eval_polar_eq_dot_gradient F v x).symm.trans (by rw [polarZero,map_zero])
  have euler (u : Vec k n) : u ⬝ᵥ gradientAt F u=3*eval u F := by
    simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
      using congrArg (eval u) hom.sum_X_mul_pderiv
  apply mul_left_cancel₀ (NeZero.ne (3:k))
  rw [←euler,translated,add_dotProduct,orthog,add_zero,euler]

/-- In residue characteristic greater than three a geometrically integral
cubic of effective rank s has a split polynomial presentation on s actual
ground-field coordinates. The quotient has no vertex directions. -/
theorem residueCubic_effectiveQuotient [Fintype k] (char : 3 < ringChar k) {F : Poly k n}
    (geo : geoForm 3 F) (rank : effective F=s) :
    ∃ (G : Poly k s) (L : Vec k n →ₗ[k] Vec k s) (J : Vec k s →ₗ[k] Vec k n),
      (∀ y, L (J y)=y) ∧ F=linearPullback L G ∧ effective G=s ∧ geoForm 3 G := by
  classical
  have nz (i : ℕ) (pos : 0 < i) (cap : i ≤ 3) : (i : k) ≠ 0 := fun z ↦
    (cap.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp z))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  have fieldSize : 3 < Fintype.card k := char.trans_le (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dim : finrank k D.range=s := by
    rw [show D.range=_ from Fintype.range_linearCombination ..]
    exact rank
  let e := (finBasisOfFinrankEq k D.range dim).equivFun
  let L := e.toLinearMap.comp D.rangeRestrict
  have onto : Function.Surjective L := e.surjective.comp D.surjective_rangeRestrict
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : L (J y)=y := DFunLike.congr_fun right y
  let G := linearPullback J F
  have hom : G.IsHomogeneous 3 := homogeneous_linearPullback J geo.1
  have equation : F=linearPullback L G := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ Finset.univ)
    · intro i
      exact ((degreeOf_le_totalDegree _ _).trans
        (geo.1.sub (homogeneous_linearPullback L hom)).totalDegree_le).trans_lt (by simpa using fieldSize)
    · intro x _
      let u := x-J (L x)
      have killed : L u=0 := by rw [show u=x-J (L x) from rfl,map_sub,split,sub_self]
      have atVertex : u ∈ vertex F := by
        change e (D.rangeRestrict u)=0 at killed
        exact congrArg Subtype.val (e.map_eq_zero_iff.mp killed)
      have shifted := cubic_eval_add_vertex geo.1 atVertex (J (L x))
      rw [show J (L x)+u=x by dsimp only [u]; abel] at shifted
      rw [map_sub,eval_linearPullback,show eval (L x) G=eval (J (L x)) F from eval_linearPullback ..,
        shifted,sub_self]
  have full := (effective_le_variables G).antisymm
    (rank.symm.le.trans ((congrArg effective equation).le.trans (effective_pullback_le_effective L G)))
  exact ⟨G,L,J,split,equation,full,splitQuotient_geoForm L J split geo hom equation⟩

end DimensionGrowth
