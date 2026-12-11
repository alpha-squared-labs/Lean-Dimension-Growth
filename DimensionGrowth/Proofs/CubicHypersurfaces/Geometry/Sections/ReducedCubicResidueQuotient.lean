/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Nullstellensatz

/-! The essential quotient of a reduced cubic over its actual residue
field, also when it factors over the algebraic closure. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n s : ℕ}

/-- In residue characteristic greater than three a geometrically squarefree
cubic of effective rank s has a split polynomial presentation on s actual
ground-field coordinates. The quotient has no vertex directions. -/
theorem reducedCubic_residueQuotient [Fintype k] (char : 3 < ringChar k) {F : Poly k n}
    (hf : F.IsHomogeneous 3) (reduced : Squarefree (geometric F)) (rank : effective F=s) :
    ∃ (G : Poly k s) (L : Vec k n →ₗ[k] Vec k s) (J : Vec k s →ₗ[k] Vec k n),
      (∀ y, L (J y)=y) ∧ F=linearPullback L G ∧ effective G=s ∧ G.IsHomogeneous 3 ∧ Squarefree (geometric G) := by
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
  have hom : G.IsHomogeneous 3 := homogeneous_linearPullback J hf
  have equation : F=linearPullback L G := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ Finset.univ)
    · intro i
      exact ((degreeOf_le_totalDegree _ _).trans
        (hf.sub (homogeneous_linearPullback L hom)).totalDegree_le).trans_lt (by simpa using fieldSize)
    · intro x _
      let u := x-J (L x)
      have killed : L u=0 := by rw [show u=x-J (L x) from rfl,map_sub,split,sub_self]
      have atVertex : u ∈ vertex F := by
        change e (D.rangeRestrict u)=0 at killed
        exact congrArg Subtype.val (e.map_eq_zero_iff.mp killed)
      have shifted := cubic_eval_add_vertex hf atVertex (J (L x))
      rw [show J (L x)+u=x by dsimp only [u]; abel] at shifted
      rw [map_sub,eval_linearPullback,show eval (L x) G=eval (J (L x)) F from eval_linearPullback ..,
        shifted,sub_self]
  have full := (effective_le_variables G).antisymm
    (rank.symm.le.trans ((congrArg effective equation).le.trans (effective_pullback_le_effective L G)))
  refine ⟨G,L,J,split,equation,full,hom,?_⟩
  let K := Alg k
  let P := (L.toMatrix'.map (algebraMap k K)).mulVecLin
  have surgeom := geometricQuotient_surjective L onto
  obtain ⟨S,rightS⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surgeom)
  have pull : geometric F=linearPullback P (geometric G) := equation ▸ linearPullback_baseChange _ L G
  have retract (f : Poly K s) : linearPullback S (linearPullback P f)=f := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,eval_linearPullback,show P (S x)=x from DFunLike.congr_fun rightS x]
  intro h dvd
  have unit : IsUnit (linearPullback P h) := reduced _ (by
    rw [pull,←map_mul]
    exact map_dvd (linearPullback P) dvd)
  exact retract h ▸ unit.map (linearPullback S)

end DimensionGrowth
