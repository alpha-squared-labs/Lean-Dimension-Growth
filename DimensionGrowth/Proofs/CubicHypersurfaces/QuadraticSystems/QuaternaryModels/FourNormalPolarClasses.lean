/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareFibreRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import Mathlib.Algebra.MvPolynomial.Funext
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.IrreduciblePolarClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences

/-! Counting the degenerate difference classes of a four-normal kernel in
at least ten original coordinates. If a difference space of rank three or four is
a section vertex direction space, `Claim.invariantVertexSmallHeight` either counts the entire equation
or gives the determinant saving on that particular class. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- A space spanned by the differences of points in a single box is
already spanned in the doubled archimedean width. -/
private theorem differenceClass_packing (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c > (0:ℝ), ∀ (U : Submodule K (Vec K n)) (Y : Set (Vec K n)) (B : ℝ),
      1 ≤ B → Y ⊆ integralBox K n B → ∀ p ∈ Y,
      let P := quotientFibreSpan U Y p
      CardBound {x ∈ Y | U.mkQ x=U.mkQ p} (c*B^(finrank K P)/planeHeight P) := by
  classical
  obtain ⟨d,hd,pack⟩ := shortSubspaceBox_count latticeMinima K n
  let R := (2:ℝ)^finrank ℚ K
  have one : 1 ≤ R := one_le_pow₀ (by norm_num)
  have dp := zero_lt_one.trans_le hd
  refine ⟨d*R^n,mul_pos dp (pow_pos (zero_lt_one.trans_le one) _),?_⟩
  intro U Y B big box p hp P
  let S := {x ∈ Y | U.mkQ x=U.mkQ p}
  let f (x : Vec K n) := x-p
  have fi : Function.Injective f := fun _ _ e ↦ sub_left_inj.mp e
  have into : Set.MapsTo f S ((P : Set _) ∩ integralBox K n (R*B)) := fun x hx ↦
    ⟨Submodule.subset_span ⟨x,hx,rfl⟩,integralDifference_mem (zero_le_one.trans big) (box hx.1) (box hp)⟩
  have sat : integralBoxSpan P (R*B)=P := le_antisymm (integralBoxSpan_le ..)
    (Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩; exact Submodule.subset_span (into hx)))
  have count := pack P (R*B) (one_le_mul_of_one_le_of_one_le one big)
  dsimp only at count
  rw [sat,mul_pow] at count
  refine ⟨Set.Finite.of_injOn into fi.injOn count.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ into fi.injOn count.1)).trans (count.2.trans ?_)⟩
  rw [←mul_assoc]
  apply div_le_div_of_nonneg_right _ (Height.mulHeight_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one (P.finrank_le.trans_eq (finrank_fin_fun K))) dp.le) (pow_nonneg (zero_le_one.trans big) _)

/-- A rank bound and an invariant section on each large difference class
give a uniform count. The quotient has `m` normal coordinates and the
allowed size of each class is a constant times `B^t`. -/
theorem singularPolarClasses_of_rankBound (K : Type) [Field K] [NumberField K]
    (n m : ℕ) (hn : 10 ≤ n) (t A ε : ℝ) (ht : 1 ≤ t) (oneA : 1 ≤ A) (ep : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ) (Z : Set (Vec K n)),
      Z ⊆ zeroBox F B → geoForm 3 F → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B → shortFree F B →
      finrank K U+m=n → (U:Set _) ⊆ singularCone F → planeHeight U ≤ A*B^((n:ℝ)-2-m-t) →
      (∀ p ∈ Z, let P := quotientFibreSpan U Z p
        (∀ h ∈ P, (hessian F h).rank ≤ 2) →
        ((∀ h ∈ P, h ∈ vertex F) ∨ ∃ h ∈ P, h ∉ vertex F ∧ ¬Irreducible (polar F h)) →
        (finrank K P : ℝ) ≤ 2*t ∧ (t < (finrank K P : ℝ) → ∃ H, invariantSection F H P)) →
      CardBound Z (C*B^((n:ℝ)-2+ε)) := by
  classical
  obtain ⟨d,dp,packing⟩ := differenceClass_packing K n
  obtain ⟨c,cp,classes⟩ := smallRadical_quotientClasses K n m
  obtain ⟨g,gp,regular⟩ := regularPolarClass_count K n ε ep
  obtain ⟨i,ip,irrCount⟩ := irreduciblePolarClass_count K n ε ep
  obtain ⟨s,sp,sectionBound⟩ := linearSection_pair_zeroBox K n (by omega) 1 ε le_rfl ep
  let C := s+(g+i+c*A*d)
  have ap := zero_lt_one.trans_le oneA
  have cpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C,cpos,?_⟩
  intro F U B Z box geo normal two coeff free dim singular price geometry
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have power := (Real.rpow_pos_of_pos bp ((n:ℝ)-2+ε)).le
  by_cases small : ∃ H P : Submodule K (Vec K n), P≤U ∧ invariantSection F H P ∧ 2 ≤ finrank K P ∧
      planeHeight P ≤ B^((finrank K P:ℝ)/2)
  · obtain ⟨H,P,sub,inv,rank,size⟩ := small
    have count := sectionBound F H P B geo normal two coeff free inv (by omega) (by simpa using size)
      (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 singular x u v (sub hu) (sub hv))
    exact (count.subset box).weaken (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [show 0 < g+i+c*A*d by positivity]) power)
  let Y := {p ∈ Z | p ∉ regularPolarClassPoints F U Z ∧ p ∉ irreduciblePolarClassPoints F U Z}
  have indices := (classes U B (by omega) one).subset (Set.image_mono
    (show Y ⊆ integralBox K n B from fun _ hp ↦ (box hp.1).1))
  let fibre (q : U.mkQ '' Y) := {x ∈ Y | U.mkQ x=q.val}
  have each (q : U.mkQ '' Y) : CardBound (fibre q) (d*B^t) := by
    obtain ⟨p,hp,pq⟩ := q.property
    let P := quotientFibreSpan U Z p
    let r := finrank K P
    have sub : P≤U := Submodule.span_le.mpr (by
      rintro _ ⟨x,⟨_,cls⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero U).mp ((map_sub U.mkQ x p).trans (sub_eq_zero.mpr cls)))
    have low : ∀ h ∈ P, (hessian F h).rank ≤ 2 := fun h hh ↦ by
      by_contra! high
      exact hp.2.1 ⟨hp.1,h,hh,high⟩
    have alternatives : (∀ h ∈ P, h ∈ vertex F) ∨ ∃ h ∈ P, h ∉ vertex F ∧ ¬Irreducible (polar F h) := by
      by_cases all : ∀ h ∈ P, h ∈ vertex F
      · exact Or.inl all
      push Not at all
      by_contra! denied
      apply hp.2.2
      refine ⟨hp.1,all,?_⟩
      intro h hh nonvertex
      exact denied.2 h hh nonvertex
    obtain ⟨cap,invariant⟩ := geometry p hp.1 low alternatives
    have raw := (packing U Z B one (fun _ hx ↦ (box hx).1) p hp.1).subset
      (S:=fibre q) (fun _ hx ↦ ⟨hx.1.1,hx.2.trans pq.symm⟩)
    apply raw.weaken
    change d*B^r/planeHeight P ≤ d*B^t
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ dp.le
    have rp : (r:ℝ) ≤ 2*t := cap
    have ph := (Height.mulHeight_pos _ : 0 < planeHeight P)
    by_cases large : t < (r:ℝ)
    · obtain ⟨H,inv⟩ := invariant large
      have twoRank : 2 ≤ r := by
        by_contra! smallRank
        have : (r:ℝ) ≤ 1 := by exact_mod_cast (show r ≤ 1 by omega)
        linarith
      have price : B^((r:ℝ)/2) ≤ planeHeight P := le_of_lt
        (lt_of_not_ge (fun contrary ↦ small ⟨H,P,sub,inv,twoRank,contrary⟩))
      apply (div_le_iff₀ ph).mpr
      calc
        _ ≤ B^(t+(r:ℝ)/2) := by
          rw [←Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le one (by linarith)
        _ ≤ _ := by rw [Real.rpow_add bp]; exact mul_le_mul_of_nonneg_left price (Real.rpow_nonneg bp.le _)
    · apply (div_le_self (pow_nonneg bp.le _) (Height.one_le_mulHeight _)).trans
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one (by linarith)
  have degenerate := cardBound_of_set_cover indices Y fibre
    (fun x hx ↦ ⟨⟨U.mkQ x,x,hx,rfl⟩,hx,rfl⟩) (by positivity) each
  have save : B^((n:ℝ)-2-m-t)*B^m*B^t = B^((n:ℝ)-2) := by
    rw [←Real.rpow_natCast B m,←Real.rpow_add bp,←Real.rpow_add bp]
    congr 1
    ring
  have total := (regular F U B Z geo.1 singular two box).union (irrCount F U B Z geo.1 singular two box)
  have combine := (total.union degenerate).subset (show Z ⊆
      (regularPolarClassPoints F U Z ∪ irreduciblePolarClassPoints F U Z) ∪ Y from by
    intro x hx
    by_cases reg : x ∈ regularPolarClassPoints F U Z
    · exact Or.inl (Or.inl reg)
    by_cases irr : x ∈ irreduciblePolarClassPoints F U Z
    · exact Or.inl (Or.inr irr)
    exact Or.inr ⟨hx,reg,irr⟩)
  apply combine.weaken
  have up : B^((n:ℝ)-2) ≤ B^((n:ℝ)-2+ε) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
  rw [← add_mul g i]
  calc
    _ ≤ (g+i)*B^((n:ℝ)-2+ε) + c*(A*B^((n:ℝ)-2-m-t))*B^m*(d*B^t) := by gcongr
    _ = (g+i)*B^((n:ℝ)-2+ε) + (c*A*d)*B^((n:ℝ)-2) := by linear_combination (c*A*d)*save
    _ ≤ (g+i+c*A*d)*B^((n:ℝ)-2+ε) := by
      rw [add_mul (g+i) (c*A*d)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left up (show 0 ≤ c*A*d by positivity))
    _ ≤ C*B^((n:ℝ)-2+ε) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) power

theorem singularPolarClasses_half_subset (K : Type) [Field K] [NumberField K]
    (n m : ℕ) (hn : 10 ≤ n) (A ε : ℝ) (oneA : 1 ≤ A) (ep : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ) (Z : Set (Vec K n)),
      Z ⊆ zeroBox F B → geoForm 3 F → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B → shortFree F B →
      finrank K U+m=n → (U:Set _) ⊆ singularCone F → planeHeight U ≤ A*B^(((n:ℝ)+2)/2-m) →
      (∀ p ∈ Z, let P := quotientFibreSpan U Z p
        (∀ h ∈ P, (hessian F h).rank ≤ 2) →
        ((∀ h ∈ P, h ∈ vertex F) ∨ ∃ h ∈ P, h ∉ vertex F ∧ ¬Irreducible (polar F h)) →
        finrank K P+6 ≤ n ∧ (3 ≤ finrank K P → ∃ H, invariantSection F H P)) →
      CardBound Z (C*B^((n:ℝ)-2+ε)) := by
  have realN : (10:ℝ) ≤ n := by exact_mod_cast hn
  let t := ((n:ℝ)-6)/2
  have two : 2 ≤ t := by dsimp [t]; linarith
  obtain ⟨C,pos,count⟩ := singularPolarClasses_of_rankBound K n m hn t A ε (by linarith) oneA ep
  refine ⟨C,pos,?_⟩
  intro F U B Z box geo normal hb coeff free dim sing height geom
  have exponent : (n:ℝ)-2-m-t = ((n:ℝ)+2)/2-m := by dsimp [t]; ring
  apply count F U B Z box geo normal hb coeff free dim sing (exponent ▸ height)
  intro p hp P low alt
  obtain ⟨cap,sectionAt⟩ := geom p hp low alt
  have size : (finrank K P : ℝ)+6 ≤ n := by exact_mod_cast cap
  refine ⟨by dsimp [t]; linarith,?_⟩
  intro large
  apply sectionAt
  change 3 ≤ finrank K P
  by_contra! few
  have : (finrank K P : ℝ) ≤ 2 := by exact_mod_cast (show finrank K P ≤ 2 by omega)
  linarith

theorem fourNormalPolarClasses_half_subset (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (A ε : ℝ) (oneA : 1 ≤ A) (ep : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ) (Z : Set (Vec K n)),
      Z ⊆ zeroBox F B → geoForm 3 F → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B → shortFree F B →
      finrank K U+4=n → (U:Set _) ⊆ singularCone F → planeHeight U ≤ A*B^(((n:ℝ)-6)/2) →
      (∀ p ∈ Z, let P := quotientFibreSpan U Z p
        (∀ h ∈ P, (hessian F h).rank ≤ 2) →
        ((∀ h ∈ P, h ∈ vertex F) ∨ ∃ h ∈ P, h ∉ vertex F ∧ ¬Irreducible (polar F h)) →
        finrank K P+6 ≤ n ∧ (3 ≤ finrank K P → ∃ H, invariantSection F H P)) →
      CardBound Z (C*B^((n:ℝ)-2+ε)) := by
  have ex : ((n:ℝ)+2)/2-(4:ℕ)=((n:ℝ)-6)/2 := by push_cast; ring
  simpa only [ex] using singularPolarClasses_half_subset K n 4 hn A ε oneA ep

/-- With four quotient coordinates, a kernel of height O(B^((n−6)/3)) pays
for all occupied classes. A degenerate class of rank 3 ≤ r ≤ n−6 costs at most
O(B^(2r/3)) unless its invariant section already gives the final estimate. -/
theorem fourNormalPolarClasses_subset (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (A ε : ℝ) (oneA : 1 ≤ A) (ep : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ) (Z : Set (Vec K n)),
      Z ⊆ zeroBox F B → geoForm 3 F → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B → shortFree F B →
      finrank K U+4=n → (U:Set _) ⊆ singularCone F → planeHeight U ≤ A*B^(((n:ℝ)-6)/3) →
      (∀ p ∈ Z, let P := quotientFibreSpan U Z p
        (∀ h ∈ P, (hessian F h).rank ≤ 2) →
        ((∀ h ∈ P, h ∈ vertex F) ∨ ∃ h ∈ P, h ∉ vertex F ∧ ¬Irreducible (polar F h)) →
        finrank K P+6 ≤ n ∧ (3 ≤ finrank K P → ∃ H, invariantSection F H P)) →
      CardBound Z (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨C,pos,count⟩ := fourNormalPolarClasses_half_subset K n hn A ε oneA ep
  refine ⟨C,pos,?_⟩
  intro F U B Z box geo normal two coeff free dim sing height geom
  have lower : (10:ℝ)≤n := by exact_mod_cast hn
  exact count F U B Z box geo normal two coeff free dim sing (height.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (zero_le_one.trans oneA))) geom

theorem fourNormalPolarClasses_zeroBox (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (A ε : ℝ) (oneA : 1 ≤ A) (ep : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B → shortFree F B →
      finrank K U+4=n → (U:Set _) ⊆ singularCone F → planeHeight U ≤ A*B^(((n:ℝ)-6)/3) →
      (∀ P ≤ U, (∀ h ∈ P, (hessian F h).rank ≤ 2) →
        ((∀ h ∈ P, h ∈ vertex F) ∨ ∃ h ∈ P, h ∉ vertex F ∧ ¬Irreducible (polar F h)) →
        finrank K P+6 ≤ n ∧ (3 ≤ finrank K P → ∃ H, invariantSection F H P)) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨C,pos,count⟩ := fourNormalPolarClasses_subset K n hn A ε oneA ep
  refine ⟨C,pos,?_⟩
  intro F U B geo normal two coeff free dim singular price geometry
  apply count F U B _ le_rfl geo normal two coeff free dim singular price
  intro p _ P low alt
  apply geometry P _ low alt
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero U).mp ((map_sub U.mkQ x p).trans (sub_eq_zero.mpr hx.2))

/-- With at least ten coordinates the long vertex pays for two powers of B in
the kernel-vertex product. This is sufficient up to H(F) ≤ B^(5/6). -/
theorem fourNormalPolarClasses_projective (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A : ℝ) (ha : 1 ≤ A) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ ¬singularCodim F 1 ∧
      coeffHeight F ≤ B^(5/6:ℝ) ∧ shortFree F (M*B) ∧
      ∃ U : Submodule K (Vec K n), finrank K U+4=n ∧ (U:Set _) ⊆ singularCone F ∧
        planeHeight U * planeHeight (kernelSpace F) ≤ A * (coeffHeight F)^4 ∧
        ∀ P ≤ U, (∀ h ∈ P, (hessian F h).rank ≤ 2) →
          ((∀ h ∈ P, h ∈ vertex F) ∨ ∃ h ∈ P, h ∉ vertex F ∧ ¬Irreducible (polar F h)) →
          finrank K P+6 ≤ n ∧ (3 ≤ finrank K P → ∃ H, invariantSection F H P)) := by
  obtain ⟨d,hd,vertex⟩ := shortFree_vertexHeight K n
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,hm,project⟩ := projectiveBoxInCoordinates I
  refine ⟨M,hm,?_⟩
  intro ε ep
  obtain ⟨c,cp,count⟩ := fourNormalPolarClasses_zeroBox K n hn (d*A) ε (one_le_mul_of_one_le_of_one_le hd ha) ep
  have mp := zero_lt_one.trans_le hm
  refine ⟨c*M^((n:ℝ)-2+ε),by positivity,?_⟩
  rintro F geo B two ⟨rank,normal,cut,free,U,dim,sing,prod,geometry⟩
  have bp : 0 < B := by linarith
  have one : 1 ≤ B := by linarith
  have grow : B ≤ M*B := le_mul_of_one_le_left bp.le hm
  have long := vertex F M B hm bp.le free
  rw [rank] at long
  have twoLong := (pow_le_pow_right₀ one (show 2 ≤ n-8 by omega)).trans long
  have hU := (Height.mulHeight_pos _ : 0 < planeHeight U)
  have ap := zero_lt_one.trans_le ha
  have four := pow_le_pow_left₀ (Height.mulHeight_pos _).le cut 4
  have budget : planeHeight U ≤ d*A*B^(4/3:ℝ) := by
    apply (mul_le_mul_iff_left₀ (pow_pos bp 2)).mp
    calc
      _ ≤ planeHeight U*(d*planeHeight (kernelSpace F)) := mul_le_mul_of_nonneg_left twoLong hU.le
      _ = d*(planeHeight U*planeHeight (kernelSpace F)) := by ring
      _ ≤ d*(A*(B^(5/6:ℝ))^4) := mul_le_mul_of_nonneg_left
        (prod.trans (mul_le_mul_of_nonneg_left four ap.le)) (zero_le_one.trans hd)
      _ = _ := by
        rw [←Real.rpow_natCast (B^(5/6:ℝ)) 4,←Real.rpow_mul bp.le,←Real.rpow_ofNat B 2, mul_assoc (d*A),
          ←Real.rpow_add bp]
        norm_num
        ring
  have upper : coeffHeight F ≤ B := cut.trans ((Real.rpow_le_rpow_of_exponent_le one
    (by norm_num : (5/6:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have nbound : (10:ℝ) ≤ n := by exact_mod_cast hn
  have height : planeHeight U ≤ d*A*(M*B)^(((n:ℝ)-6)/3) := budget.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow bp.le grow (by norm_num : 0 ≤ (4/3:ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le (one.trans grow) (by linarith))) (mul_nonneg (zero_le_one.trans hd) ap.le))
  have box := count F U (M*B) geo normal (two.trans grow) (upper.trans grow) free dim sing height geometry
  have points := project F geo.1 B one
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (box.2.trans_eq ?_)⟩
  rw [Real.mul_rpow mp.le bp.le,mul_assoc]

end DimensionGrowth
