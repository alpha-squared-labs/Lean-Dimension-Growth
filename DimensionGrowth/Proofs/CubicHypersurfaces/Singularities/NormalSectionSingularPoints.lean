/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumSurfaceFlags
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Singular points of a normal initial cubic section, counted in
the ambient point height. A section frame may have arbitrarily large
coefficients: only the degree and dimension of its linear image enter. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem linearImage_chartBound (s n b : ℕ) : ∃ D : ℕ,
    ∀ (k : Type) [Field k] [IsAlgClosed k] (Z : Set (Vec k s)) (L : Vec k s →ₗ[k] Vec k n) (d : ℕ),
      complexity Z b → dimAtMost Z d → complexity (L '' Z) D ∧ dimAtMost (L '' Z) d := by
  obtain ⟨D,image⟩ := parametrizedImage_complexity s 0 n b 1
  refine ⟨D,?_⟩
  intro k _ _ Z L d comp dim
  let f (i : Fin n) : Poly k (s+0) := ∑ j, C (L.toMatrix' i j) * X (j.castAdd 0)
  have value (z : Vec k s) (v : Vec k 0) : (fun i ↦ eval (Fin.append z v) (f i)) = L z := by
    rw [← L.toMatrix'_mulVec z]
    ext i; simp only [f,map_sum,map_mul,eval_C,eval_X,Fin.append_left,Matrix.mulVec,dotProduct]
  have eq : L '' Z = parametrizedImage Z f := by
    ext x
    constructor
    · rintro ⟨z,h,rfl⟩; exact ⟨z,h,Fin.elim0,value ..⟩
    · rintro ⟨z,h,v,rfl⟩; exact ⟨z,h,(value z v).symm⟩
  rw [eq]
  refine ⟨image k Z f comp (fun i ↦ totalDegree_finsetSum_le (fun _ _ ↦ (totalDegree_mul ..).trans (by simp))),?_⟩
  apply dimAtMost_of_affineDim_le
  exact (parametrizedImage_dimension Z f).trans (by simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost dim)

/-- A geometric cone of bounded complexity and affine dimension at
most d contains O(B^d) original projective points, independently of
its equations and their fields of definition. -/
theorem constructibleCone_heightCount_of_grid (K : Type) [Field K] [NumberField K] (n b d : ℕ)
    (grid : ∃ c : ℝ, ∀ (Z : Set (Vec (Alg K) n)) (G : Fin n → Finset (Alg K)) (L : ℕ),
      1 ≤ L → complexity Z b → dimAtMost Z d → (∀ i, (G i).card ≤ L) →
      CardBound (Z ∩ gridSet G) (c*L^d)) :
    ∃ C > (0:ℝ), ∀ Z : Set (Vec (Alg K) n), complexity Z b → dimAtMost Z d →
      (∀ x ∈ Z, ∀ a : Alg K, a • x ∈ Z) → ∀ B ≥ (1:ℝ),
      CardBound (atHeight {p : Point K n | extendVec (algebraMap K (Alg K)) p.rep ∈ Z} B) (C*B^d) := by
  classical
  obtain ⟨c,estimate⟩ := grid
  obtain ⟨a,ha,balance⟩ := balancedRepresentative K
  let A := max 1 a
  let dK := (3:ℝ)^(finrank ℚ K) * A
  have hA : 1 ≤ A := le_max_left ..
  have hK : 1 ≤ dK := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA
  refine ⟨max 1 c * dK^d,mul_pos (zero_lt_one.trans_le (le_max_left ..)) (pow_pos (zero_lt_one.trans_le hK) _),?_⟩
  intro Z comp dim cone B hB
  let ι := algebraMap K (Alg K)
  let S := {p : Point K n | extendVec ι p.rep ∈ Z}
  choose t nt fit using balance n
  let z (p : Point K n) := t p • p.rep
  let w (p : Point K n) := extendVec ι (z p)
  have project (p : Point K n) : Projectivization.mk K (z p) (smul_ne_zero (nt p) p.rep_ne_zero) = p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨t p,rfl⟩).trans p.mk_rep
  have inj : Function.Injective w := by
    intro p q h
    have eq : z p = z q := funext fun i ↦ ι.injective (congrFun h i)
    rw [← project p,← project q]; congr 1
  obtain ⟨finite,card⟩ := integralWidth_card K (A*B) (one_le_mul_of_one_le_of_one_le hA hB)
  let W := finite.toFinset
  let G (_ : Fin n) := W.image ι
  let R := max 1 W.card
  have bound : (R:ℝ) ≤ dK*B := by
    have fitW : (W.card:ℝ) ≤ dK*B := by
      simpa only [W,dK,mul_assoc,Set.ncard_eq_toFinset_card _ finite] using card
    exact_mod_cast max_le (one_le_mul_of_one_le_of_one_le hK hB) fitW
  have points := estimate Z G R (le_max_left ..) comp dim (fun _ ↦
    Finset.card_image_le.trans (le_max_right ..))
  have into : Set.MapsTo w (atHeight S B) (Z ∩ gridSet G) := by
    intro p hp
    have eq : w p = ι (t p) • extendVec ι p.rep := funext fun _ ↦ map_mul ι _ _
    refine ⟨eq ▸ cone _ hp.1 _,fun i ↦ Finset.mem_image_of_mem _ (finite.mem_toFinset.mpr ⟨(fit p).1 i,?_⟩)⟩
    exact fun v ↦ ((fit p).2 i v).trans (mul_le_mul (le_max_right ..) hp.2 p.mulHeight_pos.le (zero_le_one.trans hA))
  refine ⟨atHeight_finite S B,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn w into inj.injOn points.1)).trans
    (points.2.trans ?_)⟩
  calc
    c*(R:ℝ)^d ≤ max 1 c*(dK*B)^d := mul_le_mul (le_max_right ..)
      (pow_le_pow_left₀ (by positivity) bound d) (by positivity) (zero_le_one.trans (le_max_left ..))
    _ = _ := by rw [mul_pow,mul_assoc]

theorem constructibleCone_heightCount (K : Type) [Field K] [NumberField K] (n b d : ℕ) :
    ∃ C > (0:ℝ), ∀ Z : Set (Vec (Alg K) n), complexity Z b → dimAtMost Z d →
      (∀ x ∈ Z, ∀ a : Alg K, a • x ∈ Z) → ∀ B ≥ (1:ℝ),
      CardBound (atHeight {p : Point K n | extendVec (algebraMap K (Alg K)) p.rep ∈ Z} B) (C*B^d) := by
  obtain ⟨c,h⟩ := constructibleGrid_bound b n
  exact constructibleCone_heightCount_of_grid K n b d ⟨c,fun Z G ↦ h (Alg K) Z G d⟩

/-- Geometric integrality and the codimension-two bound for the
singular locus in a single ground-field frame of the section. -/
def normalInitialSection {K : Type} [Field K] {n : ℕ}
    (F : Poly K n) (V : Submodule K (Vec K n)) (s : ℕ) : Prop :=
  ∃ L : Vec K s →ₗ[K] Vec K n, Function.Injective L ∧ LinearMap.range L = V ∧
    geoForm 3 (linearPullback L F) ∧ dimAtMost (singularCone (geometric (linearPullback L F))) (s-3:ℕ)

/-- Every point on a normal section which fails the marked-section
condition lies in the singular locus, in this very frame. -/
theorem normalSection_singularPointCount (K : Type) [Field K] [NumberField K] (n s : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (V : Submodule K (Vec K n)), normalInitialSection F V s →
      ∀ B ≥ (1:ℝ), CardBound
        (atHeight {p : Point K n | p ∈ hypersurface F ∧ p.rep ∈ V ∧ ¬markedIntegralSection F V p.rep s} B)
        (C*B^(s-3)) := by
  obtain ⟨D,image⟩ := linearImage_chartBound s n (s+max (s+1) 3+1)
  obtain ⟨C,hC,count⟩ := constructibleCone_heightCount K n D (s-3)
  refine ⟨C,hC,?_⟩
  rintro F V ⟨L,inj,rfl,geo,dim⟩ B hB
  let G := linearPullback L F
  let ι := algebraMap K (Alg K)
  let f := geometric G
  let J := (L.toMatrix'.map ι).mulVecLin
  let Z := J '' singularCone f
  have hom : f.IsHomogeneous 3 := geo.1.map ι
  have comp : complexity (singularCone f) (s+max (s+1) 3+1) :=
    singularChart_carrier f ▸ Chart.complexity_carrier (singularChart_bounded_general hom.totalDegree_le)
  obtain ⟨complex,small⟩ := image (Alg K) _ J (s-3) comp dim
  have cone (x) (hx : x ∈ Z) (a : Alg K) : a • x ∈ Z := by
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨a • z,⟨by rw [hom.eval_smul,hz.1,mul_zero],fun i ↦ ?_⟩,map_smul J a z⟩
    rw [(show (pderiv i f).IsHomogeneous 2 from hom.pderiv).eval_smul,hz.2 i,mul_zero]
  apply (count Z complex small cone B hB).subset
  rintro p ⟨⟨hp,⟨u,hu⟩,miss⟩,height⟩
  have on : eval u G = 0 := (eval_linearPullback L u F).trans (hu.symm ▸ (show eval p.rep F = 0 from hp))
  have singular : gradientAt G u = 0 := not_ne_iff.mp (fun nz ↦ miss ⟨L,u,inj,rfl,hu,geo,on,nz⟩)
  refine ⟨⟨extendVec ι u,⟨(MvPolynomial.map_eval ι u G).symm.trans (on ▸ map_zero ι),fun i ↦ ?_⟩,?_⟩,height⟩
  · change eval (ι ∘ u) (pderiv i (geometric G)) = 0
    rw [geometric,pderiv_map,← MvPolynomial.map_eval]
    exact (congrArg ι (congrFun singular i)).trans (map_zero ι)
  · rw [← hu,← L.toMatrix'_mulVec]
    funext i
    change (∑ j, ι (L.toMatrix' i j)*ι (u j)) = ι (∑ j, L.toMatrix' i j*u j)
    simp only [map_sum,map_mul]

end DimensionGrowth
