/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarCubicGraphTest
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCoordinates
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements

/-! The six-dimensional smooth restriction in the polar estimates in singular codimension at least
five, with uniform control of projective points, the coefficients and the true short vertex
condition under the very same change of coordinates. -/

public noncomputable section
open Module MvPolynomial Matrix NumberField
open scoped Classical
namespace DimensionGrowth

private theorem coordinateCubic_height {K : Type} [Field K] [NumberField K] {n : ℕ}
    (T : Vec K n →ₗ[K] Vec K n) : ∃ C ≥ (1:ℝ), ∀ F : Poly K n, F.IsHomogeneous 3 →
      coeffHeight (linearPullback T F)≤C*coeffHeight F := by
  let D := (Finsupp.finite_of_degree_le (σ:=Fin n) 3).toFinset
  obtain ⟨C,co,measure⟩ := fixedPolynomialFunctionals_height (fun d : D ↦ (lcoeff K d.val).comp (linearPullback T).toLinearMap) 3
  refine ⟨C,co,?_⟩
  intro F hom
  let G := linearPullback T F
  have room := (homogeneous_linearPullback T hom).totalDegree_le
  have support : G.support⊆D := by
    intro j hj
    simpa only [D,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype j (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree hj).trans room
  have eq : coeffHeight G=Height.mulHeight (fun j : D ↦ G.coeff j.val) := Finsupp.mulHeight_eq_of_support_subset G.coeff D support
  exact eq.trans_le (measure F hom.totalDegree_le)

private theorem coordinateShortFree {K : Type} [Field K] [NumberField K] {n : ℕ} [Nonempty (Fin n)]
    (T : Vec K n ≃ₗ[K] Vec K n) : ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ), 1≤B →
      shortFree F (C*B) → shortFree (linearPullback T.toLinearMap F) B := by
  let A (j : Fin n × Fin n) := T.toLinearMap.toMatrix' j.1 j.2
  let H := (Nat.card (Fin n)^Height.totalWeight K : ℝ)*Height.mulHeight A
  obtain ⟨a,ao,balance⟩ := balancedIntegralTuple K
  refine ⟨max 1 (a*H),le_max_left ..,?_⟩
  intro F B one free v hv
  by_contra nz
  let y := T v
  have ny : y≠0 := T.map_ne_zero_iff.mpr nz
  have van : polar F y=0 := by
    have z := hv.1
    change polar (linearPullback T.toLinearMap F) v=0 at z
    rw [polar_linearPullback] at z
    apply MvPolynomial.funext
    intro x
    obtain ⟨w,rfl⟩ := T.surjective x
    change eval (T.toLinearMap w) (polar F (T.toLinearMap v))=eval (T.toLinearMap w) 0
    rw [←eval_linearPullback T.toLinearMap w,z,map_zero,map_zero]
  obtain ⟨u,small⟩ := balance n y ny
  have ym : y∈LinearMap.ker (Fintype.linearCombination K (fun i ↦ pderiv i F)) := by
    rw [←SetLike.mem_coe,←(vertex_kernel_rank F).1];exact van
  have scaled : u • y∈vertex F := by
    rw [(vertex_kernel_rank F).1]
    exact (LinearMap.ker _).smul_mem (u:K) ym
  have vh : Height.mulHeight v≤B := height_of_integralWidth v one (fun i ↦ ⟨hv.2.1 i,hv.2.2 i⟩)
  have cost : Height.mulHeight y≤H*Height.mulHeight v := by
    have h := Height.mulHeight_linearMap_apply_le A v
    change Height.mulHeight (T.toLinearMap.toMatrix' *ᵥ v)≤H*Height.mulHeight v at h
    rwa [T.toLinearMap.toMatrix'_mulVec] at h
  have hh : 0≤H := by dsimp [H];positivity
  have width : a*Height.mulHeight y≤max 1 (a*H)*B := calc
    _ ≤ a*(H*B) := mul_le_mul_of_nonneg_left (cost.trans (mul_le_mul_of_nonneg_left vh hh)) (zero_le_one.trans ao)
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans one)
  exact (smul_ne_zero u.ne_zero ny) (free (u • y) ⟨scaled,small.1,fun i w ↦ (small.2 i w).trans width⟩)

/-- A uniformly bounded six-coordinate chart, including uniform distortion
of all three arithmetic inputs to the next step. -/
theorem sixPolar_boxCoordinates (K : Type) [Field K] [NumberField K] (s : ℕ) :
    let n := 6+(s+1)
    ∃ M ≥ (1:ℝ), ∀ F : Poly K n, geoForm 3 F → (∃ c≥5,singularCodim F c) →
      ∃ G : Poly K n, geoForm 3 G ∧ coeffHeight G≤M*coeffHeight F ∧
        singularCone (geometric (freezeTrailing (0:Vec K (s+1)) G))⊆{0} ∧
        (∀ B ≥ (1:ℝ),shortFree F (M*B) → shortFree G B) ∧
        ∀ B ≥ (1:ℝ),(atHeight (hypersurface F) B).ncard≤(zeroBox G (M*B)).ncard := by
  intro n
  obtain ⟨D,poly⟩ := graphSection_cubicSmoothPolynomial 5 s (6+s)
  let I := Fin (6*(s+1))→Fin (D+1)
  let W (u : I) (j) := ((u j).val:K)
  choose T ready using fun u : I ↦ completeGraph (W u)
  choose m mo box using fun u : I ↦ projectiveBoxInCoordinates (T u)
  choose a ao size using fun u : I ↦ coordinateCubic_height (T u).toLinearMap
  choose q qo free using fun u : I ↦ coordinateShortFree (T u)
  let R (u : I) := max (m u) (max (a u) (q u))
  let M := 1+∑ u,R u
  have ro (u) : 1≤R u := (mo u).trans (le_max_left ..)
  have one : 1≤M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (ro i))
  have top (u : I) : R u≤M := (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (ro j)) (Finset.mem_univ u)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨M,one,?_⟩
  rintro F geo ⟨c,hc,d,dim,eq⟩
  have bound : dimAtMost (singularCone (geometric F)) (s+1:ℕ) := Or.inr ⟨d,dim,by dsimp [n] at eq;omega⟩
  obtain ⟨P,nz,deg,good⟩ := poly (Alg K) (geometric F) finSumFinEquiv (geo.1.map _) geo.2.ne_zero bound
  obtain ⟨u,hit⟩ := boundedPolynomialValue P nz deg
  let G := linearPullback (T u).toLinearMap F
  have val (x : Vec K n) : eval x F=eval ((T u).symm x) G := by simp [G,eval_linearPullback]
  have sliced : freezeTrailing (0:Vec K (s+1)) G=linearPullback (chartSectionMap finSumFinEquiv (W u)) F := by
    apply MvPolynomial.funext
    intro x
    rw [eval_freezeTrailing,show G=_ from rfl,eval_linearPullback,eval_linearPullback]
    exact congrArg (fun v ↦ eval v F) (ready u x)
  refine ⟨G,surjectiveQuotient_geoForm (T u).symm.toLinearMap (T u).symm.surjective geo val,
    (size u F geo.1).trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans ((le_max_right ..).trans (top u))) (Height.mulHeight_pos _).le),?_,?_,?_⟩
  · rw [sliced]
    change singularCone (map (algebraMap K (Alg K)) (linearPullback _ F))⊆{0}
    rw [blockGraph_baseChange]
    simpa only [W,Function.comp_def,map_natCast,geometric] using good _ hit
  · intro B bo avoid
    apply free u F B bo
    intro x hx
    exact avoid x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans ((le_max_right ..).trans (top u))) (zero_le_one.trans bo))⟩
  · intro B bo
    apply (box u F geo.1 B bo).trans
    apply Set.ncard_le_ncard _ (zeroBox_finite G _ (one_le_mul_of_one_le_of_one_le one bo))
    intro x hx
    exact ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (top u)) (zero_le_one.trans bo))⟩,hx.2⟩

end DimensionGrowth
