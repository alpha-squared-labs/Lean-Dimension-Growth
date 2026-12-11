/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightIncidence
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightModels
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
import TauCeti.NumberTheory.Height.Affine

/-! Height of the unique transverse hyperplane in the quadric-span count in effective rank at
least ten. Elimination is applied to its normalized coordinates; the auxiliary frames need not be
isolated or defined over the ground field. -/

public noncomputable section
open scoped Classical
open Module Matrix MvPolynomial Height
namespace DimensionGrowth

/-- A normalized geometric normal to a ground hyperplane comes from an
actual normalized ground vector of the same projective height. -/
theorem flagNormal_groundCoordinates {K : Type} [Field K] [NumberField K] {n : ℕ}
    (H : Submodule K (Vec K n)) (dim : finrank K H+1=n) {j : Fin n} {y : Vec (Alg K) n}
    (pivot : y j=1) (ker : (dotProductEquiv (Alg K) (Fin n) y).ker = baseSpace H) :
    ∃ a : Vec K n, extendVec (algebraMap K (Alg K)) a = y ∧ planeHeight H ≤ mulHeight a := by
  let ι := algebraMap K (Alg K)
  obtain ⟨v,nz,normal,_⟩ := hyperplane_normal_height H dim
  have extKer : (dotProductEquiv (Alg K) (Fin n) (extendVec ι v)).ker =
      (dotProductEquiv (Alg K) (Fin n) y).ker :=
    (normalKernel_baseChange nz).symm.trans ((congrArg baseSpace normal).trans ker.symm)
  have hit : v j ≠ 0 := by
    intro zero
    let x : Vec (Alg K) n := Pi.single j 1
    have mem : x ∈ (dotProductEquiv (Alg K) (Fin n) (extendVec ι v)).ker := by
      change extendVec ι v ⬝ᵥ Pi.single j 1 = 0
      simp [extendVec,zero]
    have atY : x ∈ (dotProductEquiv (Alg K) (Fin n) y).ker := extKer ▸ mem
    change y ⬝ᵥ x = 0 at atY
    simp [x,pivot] at atY
  let a := (v j)⁻¹ • v
  have an : a ≠ 0 := smul_ne_zero (inv_ne_zero hit) nz
  have own : (dotProductEquiv K (Fin n) a).ker = H := by
    rw [← normal]
    ext x
    change ((v j)⁻¹ • v) ⬝ᵥ x = 0 ↔ v ⬝ᵥ x = 0
    simp [smul_dotProduct,smul_eq_mul,hit]
  have ap : extendVec ι a j = 1 := by simp [extendVec,a,hit]
  have eq := normalizedFlagNormal_unique ap pivot
    ((normalKernel_baseChange an).symm.trans ((congrArg baseSpace own).trans ker.symm))
  exact ⟨a,eq,(hyperplane_height_le_givenNormal H a an own)⟩

/-- Permit a different pivot and a different pair of rank minors for every
cubic. The constants precede all these choices and the coefficient tuple. -/
private theorem flagChart_coordinateHeight (K : Type) [Field K] [NumberField K] (n s : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (c : FlagRankChart n s) (t : Vec K (FlagParameters n))
      (z : Vec (Alg K) (FlagFrameLength n s)) (a : Vec K n),
      let S := incidenceFibre (flagChartEquations c) (flagChartOpen c) (extendVec (algebraMap K (Alg K)) t)
      z ∈ S → (∀ w ∈ S, flagNormalEntries w = extendVec (algebraMap K (Alg K)) a) →
      ∀ i, mulHeight₁ (a i) ≤ C*mulHeight (Fin.snoc t 1)^A := by
  classical
  choose D e pos exp bound using fun c : FlagRankChart n s ↦ finiteCoordinateHeight_bound K _ _
    (flagChartEquations c) (flagChartOpen c)
  let C := (∑ c,D c)+1
  let A := (∑ c,e c)+1
  have good {f : FlagRankChart n s → ℝ} (positive : ∀ c, 0 < f c) :
      0 < (∑ c,f c)+1 ∧ ∀ c, f c ≤ (∑ c,f c)+1 := by
    have nn := Finset.sum_nonneg (s:=Finset.univ) (fun c _ ↦ (positive c).le)
    refine ⟨by linarith,fun c ↦ ?_⟩
    have le := Finset.single_le_sum (s:=Finset.univ) (fun d _ ↦ (positive d).le) (Finset.mem_univ c)
    linarith
  refine ⟨C,A,(good pos).1,(good exp).1,?_⟩
  intro c t z a S mem uniq i
  let j : Fin (FlagFrameLength n s) := flagFrameSlot (.inl i)
  let ι := IsScalarTower.toAlgHom K K (Alg K)
  have same (w) (hw : w ∈ S) : w j = ι (a i) := congrFun (uniq w hw) i
  have finite : ((fun w ↦ w j) '' S).Finite := (Set.finite_singleton (ι (a i))).subset
    (Set.image_subset_iff.mpr fun w hw ↦ same w hw)
  have size := bound c t j finite K ι (a i) ⟨z,mem,same z mem⟩
  simp only [finrank_self,Nat.cast_one,div_one,Real.rpow_one] at size
  exact size.trans (mul_le_mul ((good pos).2 c) (Real.rpow_le_rpow_of_exponent_le (one_le_mulHeight _)
    ((good exp).2 c)) (Real.rpow_nonneg (mulHeight_pos _).le _) (good pos).1.le)

/-- A chart witness has the same hyperplane as every transverse flag
of the required dimensions when that hyperplane is intrinsic. -/
private theorem flagChart_normalKernel {k : Type} [Field k] [CharZero k] {n s : ℕ}
    (c : FlagRankChart n s) (t : Vec k (FlagParameters n)) (hom : (flagCubicModel t).IsHomogeneous 3)
    (H : Submodule k (Vec k n))
    (unique : ∀ (A S J : Submodule k (Vec k n)) (R : ℕ), finrank k S=s → 3 ≤ R →
      normalFlag (flagCubicModel t) A S J R → J=H)
    (w : Vec k (FlagFrameLength n s)) (mem : w ∈ incidenceFibre (flagChartEquations c) (flagChartOpen c) t) :
    flagNormalEntries w c.1=1 ∧ (dotProductEquiv k (Fin n) (flagNormalEntries w)).ker=H := by
  obtain ⟨tests,det⟩ := (flagChart_mem_iff c t w).mp mem
  let M := flagBasisEntries w
  let Q := flagQuadricEntries w
  have full := (flagFrame_rank_iff_minor M s).mpr ⟨c.2.1.1,c.2.1.2,left_ne_zero_of_mul det⟩
  have rank := (flagFrame_rank_iff_minor (Mᵀ*Q*M) 3).mpr ⟨c.2.2.1,c.2.2.2,right_ne_zero_of_mul det⟩
  obtain ⟨dim,flag⟩ := flagFrame_to_normalFlag (flagCubicModel t) hom M Q _ tests full
  exact ⟨tests.1,unique _ _ _ _ dim rank flag⟩

/-- Polynomial height for the actual descended hyperplane. The constants
are uniform in the input cubic, in the dimensions of its vertex, and
in the fields of definition of its maximal components and their frames. -/
theorem quadricSpan_identifiedHyperplaneHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ F : Poly K n, geoForm 3 F → 8 ≤ effective F →
      singularCodim F 3 → quadricSpan F →
      ∃ H : Submodule K (Vec K n), finrank K H+1=n ∧
        (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
        (∀ (A' S' H' : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), finrank (Alg K) S'+3=n →
          3 ≤ R → normalFlag (geometric F) A' S' H' R → H'=baseSpace H) ∧
        planeHeight H ≤ C*coeffHeight F^A := by
  let s := n-3
  obtain ⟨C,A,pos,exp,bound⟩ := flagChart_coordinateHeight K n s
  refine ⟨C^n,A*(n+1),pow_pos pos _,mul_pos exp (by positivity),?_⟩
  intro F geo essential codim span
  obtain ⟨H,_,invariant,_,contains,⟨S,V,R,width,rank,flag⟩,unique⟩ :=
    quadricSpan_intrinsicHyperplane geo.1 essential codim span
  obtain ⟨a,t,polynomial,ht⟩ := flagCubicModel_normalized F geo.1
    (fun h ↦ geo.2.ne_zero (by simp [h,geometric]))
  let ι := algebraMap K (Alg K)
  let t' := extendVec ι t
  let G := flagCubicModel (n:=n) t'
  let u := Units.map ι.toMonoidHom a
  have scale : G = (u : Alg K) • geometric F := by
    rw [show G = MvPolynomial.map ι (flagCubicModel t) from (flagCubicModel_map ι t).symm,polynomial]
    simp only [smul_eq_C_mul,map_mul,MvPolynomial.map_C]
    rfl
  have hom : G.IsHomogeneous 3 := by rw [scale,smul_eq_C_mul]; exact (geo.1.map ι).C_mul _
  have sg := quadricHeight_normalFlag_scale u _ flag
  rw [← scale] at sg
  obtain ⟨j,y,M,Q,tests,full,gram,kernel⟩ := flagFrame_of_normalFlag hom sg
    (show finrank (Alg K) S=s from by dsimp [s]; omega)
  obtain ⟨p,q,minor⟩ := (flagFrame_rank_iff_minor M s).mp full.ge
  obtain ⟨l,r,gramMinor⟩ := (flagFrame_rank_iff_minor (Mᵀ*Q*M) 3).mp (gram ▸ rank)
  let c : FlagRankChart n s := (j,(p,q),(l,r))
  let z := flagFrameTuple y M Q
  obtain ⟨ys,ms,qs⟩ := flagFrameTuple_read y M Q
  have mem : z ∈ incidenceFibre (flagChartEquations c) (flagChartOpen c) t' := by
    apply (flagChart_mem_iff c t' z).mpr
    simp only [z,flagRankValue,ys,ms,qs]
    exact ⟨tests,mul_ne_zero minor gramMinor⟩
  obtain ⟨v,desc,height⟩ := flagNormal_groundCoordinates H invariant.1 tests.1 kernel
  have same : ∀ w ∈ incidenceFibre (flagChartEquations c) (flagChartOpen c) t',
      flagNormalEntries w = extendVec ι v := by
    intro w hw
    have ⟨one,kh⟩ := flagChart_normalKernel c t' hom (baseSpace H) (fun V S J R d rk f ↦ by
      have original := quadricHeight_normalFlag_scale u⁻¹ _ f
      change normalFlag ((↑u⁻¹ : Alg K) • G) V S J R at original
      rw [scale,← mul_smul,Units.inv_mul,one_smul] at original
      exact unique V S J R (by dsimp [s] at d; omega) rk original) w hw
    exact (normalizedFlagNormal_unique one tests.1 (kh.trans kernel.symm)).trans desc.symm
  have each := bound c t z v mem same
  have unit : 1 ≤ coeffHeight F := one_le_mulHeight _
  have nn : 0 ≤ coeffHeight F := zero_le_one.trans unit
  refine ⟨H,invariant.1,contains,unique,height.trans ?_⟩
  calc
    mulHeight v ≤ ∏ i,mulHeight₁ (v i) := (mulHeight_le_mulHeightAff _).trans (mulHeightAff_le_prod_mulHeight₁ _)
    _ ≤ ∏ _i : Fin n,C*coeffHeight F^A := Finset.prod_le_prod₀ (fun i _ ↦ (mulHeight₁_pos _).le)
      (fun i _ ↦ (each i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mulHeight_pos _).le ht exp.le) pos.le))
    _ = C^n*coeffHeight F^(A*n) := by rw [Fin.prod_const,mul_pow,Real.rpow_mul_natCast nn]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by nlinarith)) (pow_nonneg pos.le _)

theorem quadricSpan_hyperplaneHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ F : Poly K n, geoForm 3 F → 8 ≤ effective F →
      singularCodim F 3 → quadricSpan F → ∃ H : Submodule K (Vec K n), finrank K H+1=n ∧
        (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
        planeHeight H ≤ C*coeffHeight F^A := by
  obtain ⟨C,A,pos,exp,choose⟩ := quadricSpan_identifiedHyperplaneHeight K n
  refine ⟨C,A,pos,exp,?_⟩
  intro F geo rank cod span
  obtain ⟨H,dim,components,_,bound⟩ := choose F geo rank cod span
  exact ⟨H,dim,components,bound⟩

theorem descendedQuadricFlag_bound : Claim.descendedQuadricFlag := by
  constructor
  · intro K _ _ n F geo rank codim span
    obtain ⟨H,E,inv,vertex,components,flag,_⟩ := quadricSpan_intrinsicHyperplane geo.1 rank codim span
    exact ⟨H,E,inv.1,vertex,components,flag⟩
  · intro K _ _ n
    obtain ⟨c,u,hc,hu,hyper⟩ := quadricSpan_identifiedHyperplaneHeight K n
    obtain ⟨C,A,hC,hA,vertex⟩ := descendedSection_vertexBound K n hc hu
    refine ⟨C,A,hC,hA,?_⟩
    intro F geo rank codim span
    obtain ⟨H,dim,components,unique,small⟩ := hyper F geo rank codim span
    obtain ⟨E,equality,bound⟩ := vertex F H geo.1 small
    exact ⟨H,E,dim,equality,components,bound,unique⟩

end DimensionGrowth
