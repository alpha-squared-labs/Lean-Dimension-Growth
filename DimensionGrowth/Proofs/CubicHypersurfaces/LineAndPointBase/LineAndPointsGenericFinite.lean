/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryMixedImagePlane
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteNormalSectionHessian
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShiftRanks
import Mathlib.Algebra.MvPolynomial.Funext

/-! The quaternary map of `Claim.lineAndIsolatedPoints` has generically finite fibres whenever at least
four independent outputs vanish on a line and finitely many additional points. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {f : ℕ} {M : NormalForms k 4 f}
variable {U : Submodule k (Vec k 4)} (D : QuaternaryBaseFrame M)
variable (marked : ∀ x y,D.source (x,y)∈U ↔ x=0)

omit [Infinite k] in
private theorem point_outside {z : Vec k 4} (outside : z∉U) (on : M.mapValue z=0) :
    ∃ p ∈ M.base \ linearPoints U, ∃ a : kˣ,(a:k) • z=p.rep := by
  have nz : z≠0 := fun h ↦ outside (h ▸ U.zero_mem)
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k z nz
  have r : (a:k) • z=(Projectivization.mk k z nz).rep := rep
  refine ⟨Projectivization.mk k z nz,⟨?_,?_⟩,a,rep⟩
  · change M.mapValue (Projectivization.mk k z nz).rep=0
    rw [←r,M.quadraticValue_scale,on,smul_zero]
  · change (Projectivization.mk k z nz).rep∉U
    rw [←r]
    exact fun h ↦ outside ((Submodule.smul_mem_iff U a.ne_zero).mp h)

include marked in
/-- At each isolated base point off the line, the two mixed columns for
its normal parameter are independent. A kernel vector would give infinitely
many distinct projective base points off the prescribed line. -/
theorem QuaternaryBaseFrame.injectiveColumns_of_isolated
    (finite : (M.base \ linearPoints U).Finite) (x y : Vec k 2) (nx : x≠0)
    (base : M.mapValue (D.source (x,y))=0) : Function.Injective (D.columns x) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v zero
  by_contra nv
  let z (c : k) := D.source (x,y+c • v)
  have outside (c) : z c∉U := fun h ↦ nx ((marked ..).mp h)
  have nz (c) : z c≠0 := fun h ↦ outside c (h ▸ U.zero_mem)
  let p (c : k) := Projectivization.mk k (z c) (nz c)
  have incl : Set.range p ⊆ M.base \ linearPoints U := by
    rintro _ ⟨c,rfl⟩
    have on : M.mapValue (z c)=0 := by
      rw [show z c=D.source (x,y+c • v) from rfl,D.split_columns,map_add,map_smul,zero,smul_zero,add_zero,←D.split_columns,base]
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k (z c) (nz c)
    change M.mapValue (p c).rep=0 ∧ (p c).rep∉U
    rw [show (p c).rep=(a:k) • z c from rep.symm,M.quadraticValue_scale,on,smul_zero]
    exact ⟨rfl,fun h ↦ outside c ((Submodule.smul_mem_iff U a.ne_zero).mp h)⟩
  have inj : Function.Injective p := by
    intro a b eq
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' k ..).mp eq
    have pair : c • (x,y+b • v)=(x,y+a • v) := D.source.injective ((D.source.map_smul ..).trans hc)
    have cx : c • x=(1:k) • x := (congrArg Prod.fst pair).trans (one_smul k x).symm
    have one : c=1 := (smul_left_injective k nx) cx
    rw [one,one_smul] at pair
    exact (smul_left_injective k nv (add_left_cancel (congrArg Prod.snd pair))).symm
  exact (Set.infinite_range_of_injective inj) (finite.subset incl)

/-- In the original normal coordinates the differential at every outside
base point is injective on the full vector plane underlying the base line. -/
theorem lineAndPoints_isolatedDifferential [NeZero (2:k)] (M : NormalForms k 4 f)
    (U : Submodule k (Vec k 4)) (dim : finrank k U=2) (line : linearPoints U⊆M.base)
    (finite : (M.base \ linearPoints U).Finite) {p : Vec k 4} (outside : p∉U) (on : M.mapValue p=0) :
    Function.Injective ((jacobian M.outputs p).mulVecLin.comp U.subtype) := by
  obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M U dim (quaternaryBaseLine_values M U line)
  obtain ⟨⟨x,y⟩,rfl⟩ := D.source.surjective p
  have nx : x≠0 := fun h ↦ outside ((marked x y).mpr h)
  have inj := D.injectiveColumns_of_isolated marked finite x y nx on
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u,mem⟩ zero
  obtain ⟨⟨a,b⟩,rfl⟩ := D.source.surjective u
  obtain rfl : a=0 := (marked a b).mp mem
  have vanished := M.value_add_on_base (D.source (x,y)) (D.source (0,b)) (quaternaryBaseLine_values M U line _ mem)
  change (jacobian M.outputs (D.source (x,y))).mulVecLin (D.source (0,b))=0 at zero
  rw [zero,add_zero,←map_add,show (x,y)+(0,b)=(x,y+b) from Prod.ext (add_zero _) rfl,
    D.split_columns,D.split_columns x y,map_add] at vanished
  have bzero : b=0 := inj ((add_eq_left.mp (add_left_cancel vanished)).trans (map_zero _).symm)
  apply Subtype.ext
  change D.source (0,b)=0
  rw [bzero]; exact D.source.map_zero

/-- The binary determinant equation for a marked projective direction. -/
private def directionEquation (u : Vec k 2) : Poly k 2 :=
  X 0 * C (u 1) - X 1 * C (u 0)

omit [Infinite k] in
private theorem directionEquation_ne_zero {u : Vec k 2} (nz : u≠0) : directionEquation u≠0 := by
  intro eq
  have v (x : Vec k 2) : x 0*u 1 - x 1*u 0=0 := by
    simpa only [directionEquation,map_sub,map_mul,eval_X,eval_C,map_zero] using congrArg (eval x) eq
  apply nz
  funext i
  fin_cases i
  · simpa using v ![0,1]
  · simpa using v ![1,0]

/-- With an isolated point, one mixed minor is nonzero. Outside the finitely
many projected base directions its principal open contains no zero of the
quadrics. A non-generically-finite map would have a zero on each such slice. -/
theorem lineAndPoints_genericallyFinite [CharZero k] [IsAlgClosed k] (M : NormalForms k 4 f)
    (many : 4≤f) (shape : lineAndPoints M.base) : M.genericallyFinite := by
  classical
  obtain ⟨U,two,line,finite,⟨p,on,outside⟩⟩ := shape
  obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M U two (quaternaryBaseLine_values M U line)
  obtain ⟨⟨x₀,y₀⟩,rep⟩ := D.source.surjective p.rep
  have nx₀ : x₀≠0 := fun zero ↦ outside (show p.rep∈U from rep ▸ (marked ..).mpr zero)
  change M.mapValue p.rep=0 at on
  have inj := D.injectiveColumns_of_isolated marked finite x₀ y₀ nx₀ (rep.symm ▸ on)
  obtain ⟨i,h,j,l,nz⟩ : ∃ i h j l,D.mixedMinor i h j l≠0 := by
    by_contra! minors
    rcases D.mixedMinor_dichotomy minors with ⟨w,nw,fixed⟩|⟨y,ny,ker⟩
    · have le : (D.columns x₀).range ≤ k ∙ w := by rintro _ ⟨y,rfl⟩; exact fixed _ _
      have cap := Submodule.finrank_mono le
      rw [LinearMap.finrank_range_of_inj inj,finrank_fin_fun,finrank_span_singleton nw] at cap
      omega
    · exact ny (inj ((ker x₀).trans (map_zero _).symm))
  let S := M.base \ linearPoints U
  let : Fintype S := finite.fintype
  let u (q : S) := (D.source.symm q.val.rep).1
  have nu (q : S) : u q≠0 := fun zero ↦ q.property.2 (show q.val.rep∈U by
    rw [←D.source.apply_symm_apply q.val.rep]; exact (marked ..).mpr zero)
  let W := D.mixedMinor i h j l * ∏ q : S,directionEquation (u q)
  have nw : W≠0 := mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr fun q _ ↦ directionEquation_ne_zero (nu q))
  obtain ⟨x,test⟩ : ∃ x : Vec k 2,eval x W≠0 := by
    by_contra! van
    exact nw (MvPolynomial.funext fun x ↦ (van x).trans (map_zero _).symm)
  rw [show W=_ from rfl,map_mul,map_prod] at test
  have full := D.rank_of_mixedMinor (left_ne_zero_of_mul test)
  have good (q : S) := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul test)) q (Finset.mem_univ q)
  have nx : x≠0 := by
    intro zero
    have bad := good ⟨p,on,outside⟩
    simp [directionEquation,zero] at bad
  by_contra failure
  obtain ⟨y,hy⟩ := D.centre_mem_columns_of_not_genericallyFinite many failure x full
  have base : M.mapValue (D.source (x,-y))=0 := by rw [D.split_columns,map_neg,hy,add_neg_cancel]
  obtain ⟨q,mem,a,eq⟩ := point_outside (fun h ↦ nx ((marked ..).mp h)) base
  let v : S := ⟨q,mem⟩
  have dir : u v=(a:k) • x := congrArg Prod.fst (show D.source.symm q.rep=(a:k) • (x,-y) by
    rw [←eq,map_smul,D.source.symm_apply_apply])
  apply good v
  simp [directionEquation,dir]
  ring

end DimensionGrowth
