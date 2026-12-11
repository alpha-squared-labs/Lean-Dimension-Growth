/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverLocalOrder
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Statements.Sources
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The sum of smooth and singular projective class weights. The
leading finite-field constant is inherited from the count of the
affine cone. The singular contribution has one lower dimension. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem projectiveCone_vectorCount {k : Type} [Field k] [Fintype k] {N : ℕ}
    (S : Finset (Point k N)) (Z : Set (Vec k N))
    (lifted : ∀ p ∈ S, ∀ a : kˣ, (a:k) • p.rep ∈ Z) : S.card*(Fintype.card k-1) ≤ Z.ncard := by
  let f (z : S × kˣ) : Z := ⟨(z.2:k) • z.1.val.rep,lifted _ z.1.property z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨x,s⟩ ⟨y,t⟩ eq
    have h : s • x.val.rep = t • y.val.rep := congrArg Subtype.val eq
    have same : x = y := Subtype.ext (by
      rw [← x.val.mk_rep,← y.val.mk_rep]
      apply (Projectivization.mk_eq_mk_iff k ..).mpr
      exact ⟨s⁻¹*t,by rw [mul_smul,← h,inv_smul_smul]⟩)
    subst y
    exact Prod.ext rfl (Units.ext (smul_left_injective k x.val.rep_ne_zero h))
  simpa only [Nat.card_prod,Nat.card_units,Nat.card_eq_fintype_card (α:=k),
    Nat.card_eq_fintype_card (α:=S),Fintype.card_coe,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f inj

/-- For a geometrically integral hypersurface of dimension n, the
rational singular cone has O(q^n) affine vectors uniformly in the form. -/
theorem projectiveResidue_singularConeCount (n δ : ℕ) (positive : 0 < δ) :
    ∃ C ≥ (0:ℝ), ∀ (k : Type) [Field k] [Fintype k], δ < ringChar k → ∀ F : Poly k (n+2),
      geoForm δ F → CardBound (singularCone F) (C*residueSize k^n) := by
  let N := n+2
  let D := max (N+1) δ
  obtain ⟨c,cnt⟩ := finiteFieldConstructible_count (N+D+1) N
  refine ⟨max 0 c,le_max_left ..,?_⟩
  intro k _ _ large F geo
  let ι := algebraMap k (Alg k)
  let H := geometric F
  have hom : H.IsHomogeneous δ := geo.1.map ι
  have d : H.totalDegree = δ := hom.totalDegree geo.2.ne_zero
  have nr : (δ : Alg k) ≠ 0 := by
    let : CharP (Alg k) (ringChar (Alg k)) := ringChar.charP _
    have lt := large.trans_eq (Algebra.ringChar_eq k (Alg k))
    intro z
    exact positive.ne' (CharP.natCast_injOn_Iio (Alg k) (ringChar (Alg k)) lt (by omega : 0 < ringChar (Alg k)) (by simpa using z))
  obtain ⟨j,nj⟩ : ∃ j, pderiv j H ≠ 0 := by
    by_contra! vanish
    have hz : C (δ:Alg k)*H = 0 := by
      simpa only [vanish,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] using hom.sum_X_mul_pderiv.symm
    exact (mul_ne_zero (MvPolynomial.C_ne_zero.mpr nr) geo.2.ne_zero) hz
  have proper : ¬H ∣ pderiv j H := by
    intro h
    have lower := totalDegree_le_of_dvd_of_isDomain h nj
    rw [d,(show (pderiv j H).IsHomogeneous (δ-1) from hom.pderiv).totalDegree nj] at lower
    omega
  have dim : dimAtMost (singularCone H) n := by
    rcases Set.eq_empty_or_nonempty (singularCone H) with empty | present
    · exact Or.inl empty
    obtain ⟨r,eq,le⟩ := properIntersection_dimension H (pderiv j H) geo.2 proper _ present
      (fun _ h ↦ h.1) (fun _ h ↦ h.2 j)
    exact Or.inr ⟨r,eq,by exact_mod_cast (show r ≤ n by omega)⟩
  have bounded : (singularChart H).bounded D := by
    refine ⟨by simp [singularChart,D,N],?_⟩
    intro g hg
    simp only [singularChart,List.append_nil,List.mem_cons,List.mem_ofFn] at hg
    rcases hg with rfl | ⟨i,rfl⟩
    · exact d.le.trans (le_max_right ..)
    · exact (totalDegree_pderiv_le ..).trans (by dsimp only [D]; omega)
  have bound := cnt k (singularCone H) n (singularChart_carrier H ▸ Chart.complexity_carrier bounded) dim
  apply (bound.subset ?_).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by unfold residueSize; positivity))
  intro x hx
  change (ι ∘ x) ∈ singularCone H
  refine ⟨(map_eval ι x F).symm.trans (by rw [hx.1,map_zero]),fun i ↦ ?_⟩
  change eval (ι ∘ x) (pderiv i (MvPolynomial.map ι F)) = 0
  rw [pderiv_map,←map_eval,hx.2,map_zero]

private theorem weightedClassBound {q z a s c d : ℝ} (two : 2 ≤ q) (zp : 0 ≤ z)
    (cp : 0 ≤ c) (dp : 0 ≤ d) (all : a*(q-1) ≤ q*z+c*z*Real.sqrt q) (sing : s*(q-1) ≤ d*z) :
    a+s ≤ z+2*(c+d+1)*(z/Real.sqrt q) := by
  have qp : 0 < q := by linarith
  have root : 1 ≤ Real.sqrt q := (Real.one_le_sqrt).mpr (by linarith)
  have pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr qp
  have twofold : q ≤ 2*(q-1) := by linarith
  have raw : (a+s-z)*(q-1) ≤ (c*Real.sqrt q+d+1)*z := by linarith [all,sing]
  have fac : c*Real.sqrt q+d+1 ≤ (c+d+1)*Real.sqrt q := by nlinarith [mul_le_mul_of_nonneg_left root dp]
  have scale : (c+d+1)*Real.sqrt q*z = (c+d+1)*(z/Real.sqrt q)*q := by
    field_simp
    nlinarith [Real.sq_sqrt qp.le]
  have bound := (raw.trans (mul_le_mul_of_nonneg_right fac zp)).trans (scale.le.trans
    (mul_le_mul_of_nonneg_left twofold (mul_nonneg (by linarith) (div_nonneg zp pos.le))))
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_right (a := q-1) ?_ (by linarith)
  convert bound using 1
  ring

/-- The single dimension and degree of the affine finite-field estimate. -/
def finiteFieldHypersurfaceCountAt (n δ : ℕ) : Prop :=
  ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
    ∀ F : Poly k (n+1), F.totalDegree = δ → Irreducible (geometric F) →
    let q : ℝ := Fintype.card k
    CardBound {y : Vec k (n+1) | eval y F = 0} (q^n + C*q^((n:ℝ)-1/2))

/-- The residue determinant only requires the homogeneous equations of its
affine cones. Here `n` is the dimension of such a cone. -/
def finiteFieldConeCountAt (n δ : ℕ) : Prop :=
  ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
    ∀ F : Poly k (n+1), geoForm δ F → let q := residueSize k
    CardBound {y : Vec k (n+1) | eval y F = 0} (q^n + C*q^((n:ℝ)-1/2))

/-- The determinant at degree δ uses only residue characteristics greater
than δ. The counting constants are still uniform over all those fields. -/
def finiteFieldGoodConeCountAt (n δ : ℕ) : Prop :=
  ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], δ < ringChar k →
    q₀ ≤ Fintype.card k → ∀ F : Poly k (n+1), geoForm δ F → let q := residueSize k
    CardBound {y : Vec k (n+1) | eval y F=0} (q^n + C*q^((n:ℝ)-1/2))

theorem finiteFieldGoodConeCount_of_all {n δ : ℕ} (all : finiteFieldConeCountAt n δ) : finiteFieldGoodConeCountAt n δ := by
  obtain ⟨c,Q,hc,hQ,count⟩ := all
  exact ⟨c,Q,hc,hQ,fun k _ _ _ ↦ count k⟩

theorem finiteFieldConeCount_of_affine {n δ : ℕ} (count : finiteFieldHypersurfaceCountAt n δ) :
    finiteFieldConeCountAt n δ := by
  obtain ⟨c,q₀,cp,one,ff⟩ := count
  refine ⟨c,q₀,cp,one,?_⟩
  intro k _ _ large F form
  exact ff k large F (form.1.totalDegree (fun z ↦ form.2.ne_zero (by simp [geometric,z]))) form.2

def projectiveWeightedClassEstimate (n δ : ℕ) : Prop :=
  ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], δ < ringChar k →
      q₀ ≤ Fintype.card k → ∀ (F : Poly k (n+2)), geoForm δ F → ∀ S : Finset (Point k (n+2)),
      (∀ p ∈ S, eval p.rep F = 0) →
      let q := residueSize k
      (S.card:ℝ)+(δ:ℝ)*((S.filter (fun p ↦ p.rep ∈ singularCone F)).card:ℝ) ≤ q^n+C*(q^n/Real.sqrt q)

/-- The weighted count needed for the determinant uses the affine point
estimate for its cone and the independently proved singular-cone count. -/
theorem projectiveResidue_weightedCountOfGoodCone (n δ : ℕ) (degree : 2 ≤ δ)
    (ff : finiteFieldGoodConeCountAt (n+1) δ) : projectiveWeightedClassEstimate n δ := by
  obtain ⟨c,q₀,hc,hq₀,count⟩ := ff
  obtain ⟨d,hd,singular⟩ := projectiveResidue_singularConeCount n δ (by omega)
  refine ⟨2*(c+(δ:ℝ)*d+1),q₀,by positivity,hq₀,?_⟩
  intro k _ _ large size F geo S on q
  have two : 2 ≤ q := by
    change 2 ≤ (Fintype.card k:ℝ)
    exact_mod_cast (show 2 ≤ Fintype.card k from Fintype.one_lt_card)
  have qp : 0 < q := by linarith
  let T := S.filter (fun p ↦ p.rep ∈ singularCone F)
  have cone := count k large size F geo
  have vectors := projectiveCone_vectorCount S {x | eval x F = 0} (fun p hp a ↦ by
    change eval ((a:k) • p.rep) F = 0; rw [geo.1.eval_smul,on p hp,mul_zero])
  have badVec := projectiveCone_vectorCount T (singularCone F) (fun p hp a ↦ by
    have h := (Finset.mem_filter.mp hp).2
    exact ⟨by rw [geo.1.eval_smul,h.1,mul_zero],fun j ↦ by
      rw [(show (pderiv j F).IsHomogeneous (δ-1) from geo.1.pderiv).eval_smul,h.2 j,mul_zero]⟩)
  have exponent : q^(((n+1:ℕ):ℝ)-1/2) = q^n*Real.sqrt q := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_add qp,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have cv := (Nat.cast_le (α:=ℝ)).mpr vectors
  have cs := (Nat.cast_le (α:=ℝ)).mpr badVec
  simp only [Nat.cast_mul,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_pos.ne'),Nat.cast_one] at cv cs
  have all : (S.card:ℝ)*(q-1) ≤ q*q^n+c*q^n*Real.sqrt q := by
    have upper := cv.trans cone.2
    change (S.card:ℝ)*(q-1) ≤ q^(n+1)+c*q^(((n+1:ℕ):ℝ)-1/2) at upper
    rw [exponent,pow_succ] at upper
    convert upper using 1
    ring
  have sing := cs.trans (singular k large F geo).2
  change (T.card:ℝ)*(q-1) ≤ d*q^n at sing
  have weighted : ((δ:ℝ)*T.card)*(q-1) ≤ ((δ:ℝ)*d)*q^n := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left sing (Nat.cast_nonneg δ (α:=ℝ))
  exact weightedClassBound two (pow_nonneg qp.le n) hc (mul_nonneg (Nat.cast_nonneg _) hd) all weighted

theorem projectiveResidue_weightedCountOfCone (n δ : ℕ) (degree : 2 ≤ δ)
    (ff : finiteFieldConeCountAt (n+1) δ) : projectiveWeightedClassEstimate n δ :=
  projectiveResidue_weightedCountOfGoodCone n δ degree (finiteFieldGoodConeCount_of_all ff)

theorem projectiveResidue_weightedCountAt (n δ : ℕ) (degree : 2 ≤ δ)
    (ff : finiteFieldHypersurfaceCountAt (n+1) δ) : projectiveWeightedClassEstimate n δ :=
  projectiveResidue_weightedCountOfCone n δ degree (finiteFieldConeCount_of_affine ff)

theorem projectiveResidue_weightedCount (ff : Claim.finiteFieldHypersurfaceCount) (n δ : ℕ)
    (degree : 2 ≤ δ) : projectiveWeightedClassEstimate n δ :=
  projectiveResidue_weightedCountAt n δ degree (ff (n+1) δ (by omega) degree)

end DimensionGrowth
