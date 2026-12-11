/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.BoundedSmoothBlockCharts
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Complete the eight pivot directions over the fixed number field.
Only finitely many changes of coordinates are used, so a single relative
height constant transfers every equation to its integral coordinate box. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private theorem blockGraph_baseChange {k E : Type} [Field k] [Field E] {m s : ℕ} (φ : k →+* E)
    (W : Vec k (m*s)) (F : Poly k (m+s)) :
    map φ (linearPullback (chartSectionMap finSumFinEquiv W) F)=
      linearPullback (chartSectionMap finSumFinEquiv (φ ∘ W)) (map φ F) := by
  rw [linearPullback_baseChange]
  apply congrArg (fun L : Vec E m →ₗ[E] Vec E (m+s) ↦ linearPullback L (map φ F))
  apply LinearMap.toMatrix'.injective
  rw [Matrix.toMatrix'_mulVecLin]
  ext i j
  change φ (chartSectionMap finSumFinEquiv W (Pi.single j 1) i)=
    chartSectionMap finSumFinEquiv (φ ∘ W) (Pi.single j 1) i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin s ≃ Fin (m+s)).surjective i
  cases i with
  | inl i => simp [chartSectionMap,chartVector,Pi.single_apply,apply_ite φ]
  | inr i => simp [chartSectionMap,chartVector,entryMatrix]

private theorem completeGraph {k : Type} [Field k] {m s : ℕ} (W : Vec k (m*s)) :
    ∃ e : Vec k (m+s) ≃ₗ[k] Vec k (m+s), ∀ x : Vec k m,
      e (Fin.append x (0:Vec k s))=chartSectionMap finSumFinEquiv W x := by
  let J : Vec k m →ₗ[k] Vec k (m+s) :=
    { toFun := fun x ↦ Fin.append x 0
      map_add' := fun x y ↦ by funext i;cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
      map_smul' := fun a x ↦ by funext i;cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat] }
  have hj : Function.Injective J := fun x y h ↦ funext fun i ↦ by simpa [J] using congrFun h (i.castAdd s)
  let j := LinearEquiv.ofInjective J hj
  let l := LinearEquiv.ofInjective (chartSectionMap finSumFinEquiv W) (chartSectionMap_injective ..)
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (j.symm.trans l)
  exact ⟨e,fun x ↦ by simpa [j,l,J] using (he (j x)).symm⟩

/-- The actual zero block of the transformed equation is geometrically
smooth, and the same bounded distortion controls the original projective
height for every coefficient tuple. -/
theorem largeCodimension_boxCoordinates (K : Type) [Field K] [NumberField K] (s : ℕ) :
    let n := 8+(s+1)
    ∃ M ≥ (1:ℝ), ∀ (F : Poly K n), geoForm 3 F → (∃ c≥7,singularCodim F c) →
      ∃ G : Poly K n, geoForm 3 G ∧ effective G=effective F ∧
        singularCone (geometric (freezeTrailing (0:Vec K (s+1)) G))⊆{0} ∧
        ∀ B ≥ (1:ℝ), (atHeight (hypersurface F) B).ncard≤(zeroBox G (M*B)).ncard := by
  intro n
  obtain ⟨D,grid⟩ := eightSmooth_integerChart s
  let I := Fin (8*(s+1)) → Fin (D+1)
  let W (u : I) (j) := ((u j).val:K)
  choose e complete using fun u : I ↦ completeGraph (W u)
  choose a ha transfer using fun u : I ↦ projectiveBoxInCoordinates (e u)
  let M := 1+∑ u,a u
  have one : 1≤M := le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (ha u))
  have wide (u : I) : a u≤M := (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (ha j))
    (Finset.mem_univ u)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨M,one,?_⟩
  rintro F geo ⟨c,hc,d,dim,eq⟩
  have dim' : dimAtMost (singularCone (geometric F)) (s+1:ℕ) := Or.inr ⟨d,dim,by dsimp [n] at eq;omega⟩
  obtain ⟨u,clean⟩ := grid (Alg K) (geometric F) (geo.1.map _) geo.2.ne_zero dim'
  let G := linearPullback (e u).toLinearMap F
  have values (x : Vec K n) : eval x F=eval ((e u).symm x) G := by simp [G,eval_linearPullback]
  have sliceEq : freezeTrailing (0:Vec K (s+1)) G=linearPullback (chartSectionMap finSumFinEquiv (W u)) F := by
    apply MvPolynomial.funext
    intro x
    dsimp only [G]
    rw [eval_freezeTrailing,eval_linearPullback,eval_linearPullback]
    exact congrArg (fun v ↦ eval v F) (complete u x)
  refine ⟨G,surjectiveQuotient_geoForm (e u).symm.toLinearMap (e u).symm.surjective geo values,
    (surjectiveQuotient_effective (e u).symm.toLinearMap (e u).symm.surjective values).symm,?_,?_⟩
  · rw [sliceEq]
    change singularCone (map (algebraMap K (Alg K)) _)⊆{0}
    rw [blockGraph_baseChange]
    simpa only [Function.comp_def,W,map_natCast,geometric] using clean
  · intro B unit
    apply (transfer u F geo.1 B unit).trans
    apply Set.ncard_le_ncard _ (zeroBox_finite G _ (one_le_mul_of_one_le_of_one_le one unit))
    intro x hx
    exact ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans
      (mul_le_mul_of_nonneg_right (wide u) (zero_le_one.trans unit))⟩,hx.2⟩

end DimensionGrowth
