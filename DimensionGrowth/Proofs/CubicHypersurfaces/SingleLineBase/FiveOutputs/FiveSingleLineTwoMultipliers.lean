/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineCommonFactorClasses
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolar
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent

/-! If the multiplier space is at most two-dimensional and its trace on the
fixed hyperplane has a kernel, one actual short difference supplies the
second bounded normal for a binary polar system. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem commonFactor_twoMultiplierClassPoints (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3≤n)
    (D η : ℝ) (one : 1≤D) (pos : 0<η) : ∃ C>(0:ℝ),∀ (F : Poly K n)
      (S V : Submodule K (Vec K n)) (a : Vec K n) (L : V →ₗ[K] Vec K n) (B : ℝ) (X : Set (Vec K n)),
      geoForm 3 F → singularCodim F 3 → 2≤B → shortFree F B → coeffHeight F≤D*B^D → X⊆zeroBox F B →
      (S:Set _)⊆singularCone F → 2≤finrank K S → planeHeight S≤D*B^(finrank K S-2) → V≤S → a≠0 →
      Height.mulHeight a≤D*B^D → (∀ h : V,polar F h.val=linForm a*linForm (L h)) → finrank K L.range≤2 →
      CardBound (polarClassPointsIn S V X) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨r,hr,regular⟩ := commonFactor_injectiveClassPoints K n hn D η one pos
  obtain ⟨q,hq,normalHeight⟩ := cubicPolarFactor_normalHeight K n (by omega)
  let R := (2:ℝ)^finrank ℚ K
  let M := max (D+1) (q*D*R)
  have dM : D≤M := (by linarith : D≤D+1).trans (le_max_left ..)
  have mOne := one.trans dM
  obtain ⟨b,hb,binary⟩ := binaryRadical_classPoints K n (by omega) M η mOne pos
  obtain ⟨i,hi,reps⟩ := pencilRoot_singletons K n D η one pos
  obtain ⟨t,ht,trivial⟩ := shortPolarClassDifferences_of_injectiveSubsets latticeMinima K n i 1 η hi zero_lt_one
  obtain ⟨d,hd,cut⟩ := cubicHyperplane_zeroBox K n
  let C := max r (max b (d+t))
  refine ⟨C,hr.trans_le (le_max_left ..),?_⟩
  intro F S V a L B X geo cod big free fh box sing rank price sub na ah factor small
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  let H := (dotProductEquiv K _ a).ker
  let Z := polarClassPointsIn S V X
  let Y := {x∈Z | x∉H}
  have dh : finrank K H+1=n := by simpa [H] using
    (dotProductEquiv K _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr na)
  have boost {z : ℝ} (le : z≤C) : z*B^((n:ℝ)-2+η)≤C*B^((n:ℝ)-2+η) :=
    mul_le_mul_of_nonneg_right le (Real.rpow_nonneg bp.le _)
  by_cases inject : ∀ v∈L.range,(∀ x∈H,v ⬝ᵥ x=0) → v=0
  · exact (regular F S V a L B X geo big free fh box sing rank price sub na factor inject).weaken (boost (le_max_left ..))
  push Not at inject
  obtain ⟨v,vr,van,nv⟩ := inject
  have mark : a∈L.range := by
    let N := coordinateAnnihilator H
    have dim := coordinateAnnihilator_rank H
    have line : finrank K N=1 := by change finrank K H+finrank K N=n at dim;omega
    let z : N := ⟨v,(mem_coordinateAnnihilator ..).mpr van⟩
    let w : N := ⟨a,(mem_coordinateAnnihilator ..).mpr (fun _ h ↦ h)⟩
    obtain ⟨s,eq⟩ := exists_smul_eq_of_finrank_eq_one line (show z≠0 from fun e ↦ nv (congrArg Subtype.val e)) w
    exact (show s • v=a from congrArg Subtype.val eq) ▸ L.range.smul_mem s vr
  let keep (h : Vec K n) := h∉vertex F ∧ ∃ x∈Y,eval x (polar F h)=0
  by_cases witness : ∃ h : V,h.val∈integralBox K n (R*B) ∧ keep h.val
  · obtain ⟨h,short,nvertex,x,hx,root⟩ := witness
    let v := L h
    let J := (dotProductEquiv K _ v).ker
    let T := H⊓J
    have nz : v≠0 := fun e ↦ nvertex (by change polar F h.val=0;rw [factor h,show L h=0 from e];simp [linForm])
    have val (y s : Vec K n) : eval s (linForm y)=y ⬝ᵥ s := by simp [linForm,dotProduct]
    rw [factor h,map_mul,val a x,val (L h) x] at root
    have vx : x∈J := (mul_eq_zero.mp root).resolve_left hx.2
    have inside : ¬J≤H := fun le ↦ hx.2 (le vx)
    have dj : finrank K J+1=n := by simpa [J] using
      (dotProductEquiv K _ v).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nz)
    have strict : T<J := lt_of_le_of_ne inf_le_right (fun eq ↦ inside (eq ▸ (inf_le_left : T≤H)))
    have sd := Submodule.finrank_lt_finrank_of_lt strict
    have sum := Submodule.finrank_sup_add_finrank_inf_eq H J
    have upper := (H⊔J : Submodule K _).finrank_le.trans_eq (finrank_fin_fun K)
    change finrank K (H⊔J : Submodule K _)+finrank K T=finrank K H+finrank K J at sum
    have td : finrank K T+2=n := by omega
    have independent : a∉K ∙ v := by
      rintro mem
      obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp mem
      apply hx.2
      change a ⬝ᵥ x=0
      rw [←eq,smul_dotProduct,show v ⬝ᵥ x=0 from vx,smul_zero]
    let span := (K ∙ v)⊔(K ∙ a)
    have size : finrank K span=2 := (Submodule.finrank_sup_span_singleton independent).trans (by rw [finrank_span_singleton nz])
    have rangeEq : span=L.range := Submodule.eq_of_le_of_finrank_le
      (sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr (show v∈L.range from ⟨h,rfl⟩))
        ((Submodule.span_singleton_le_iff_mem ..).mpr mark)) (size.symm ▸ small)
    have rad : V≤pencilTangentRadical F T := by
      intro u hu
      have both := splitPolar_radicalInFactors geo.1 V (fun _ h ↦ sing (sub h)) h.property a v na nz (factor h) u hu
      refine (mem_pencilTangentRadical ..).mpr ⟨both,?_⟩
      intro z hz
      let v' : V := ⟨u,hu⟩
      have lz : L v' ⬝ᵥ z=0 := by
        obtain ⟨y,hy,w,hw,eq⟩ := Submodule.mem_sup.mp (show L v'∈span from rangeEq ▸ ⟨v',rfl⟩)
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
        obtain ⟨e,rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [←eq,add_dotProduct,smul_dotProduct,smul_dotProduct,show a ⬝ᵥ z=0 from hz.1,show v ⬝ᵥ z=0 from hz.2,smul_zero,smul_zero,add_zero]
      rw [cubicHessian_mul_swap geo.1 z u,←show quadricHessian K n (polar F u)=hessian F u from cubicHessianMap_apply geo.1 u]
      apply (quadric_translate_iff _ (cubicPolar_homogeneous geo.1 u) z).mp
      intro y
      rw [show polar F u=linForm a*linForm (L v') from factor v']
      simp only [map_mul,val,dotProduct_add,show a ⬝ᵥ z=0 from hz.1,lz,add_zero]
    have scale := one_le_mul_of_one_le_of_one_le (show 1≤R from one_le_pow₀ (by norm_num)) bo
    have base : D*B^D≤M*B^M := mul_le_mul dM (Real.rpow_le_rpow_of_exponent_le bo dM)
      (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
    have vh : Height.mulHeight v≤M*B^M := calc
      _ ≤ q*coeffHeight F*(R*B) := normalHeight F v h _ geo.1 nz (factor h ▸ dvd_mul_left ..) nvertex scale short
      _ ≤ q*(D*B^D)*(R*B) := by gcongr
      _ = (q*D*R)*B^(D+1) := by rw [Real.rpow_add_one bp.ne'];ring
      _ ≤ _ := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..))
        (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
    exact (binary F S V T a v B X geo cod big free box sing rank
      (price.trans (mul_le_mul_of_nonneg_right dM (pow_nonneg bp.le _))) sub rad td rfl (ah.trans base) vh
      (fh.trans base)).weaken (boost ((le_max_left ..).trans (le_max_right ..)))
  · have rest : CardBound Y (t*B^((n:ℝ)-2+η)) := by
      apply trivial F S V B Y keep geo.1 bo free sing sub (fun _ hx ↦ box hx.1.1)
      · intro U uu inj;exact reps S B U bo rank price (fun _ hx ↦ (box (uu hx).1.1).1) inj
      · intro x hx y hy mem nv
        refine ⟨hy.1.2 (Submodule.subset_span ⟨x,⟨hx.1.1,?_⟩,rfl⟩),nv,y,hy,
          smallRadical_actualPolar geo.1 (box hx.1.1).2 (box hy.1.1).2 (sing mem)⟩
        apply sub_eq_zero.mp;rw [←map_sub];exact (Submodule.Quotient.mk_eq_zero S).mpr mem
      · intro h hv short visit;exact (witness ⟨⟨h,hv⟩,short,visit⟩).elim
    have all := ((cut F H B geo dh bo).union rest).subset (S:=Z) (by
      intro x hx;by_cases z : x∈H
      · exact Or.inl ⟨box hx.1,z⟩
      · exact Or.inr ⟨hx,z⟩)
    apply all.weaken
    calc d*B^((n:ℝ)-2)+t*B^((n:ℝ)-2+η) ≤ d*B^((n:ℝ)-2+η)+t*B^((n:ℝ)-2+η) := by
           gcongr;linarith
       _ = (d+t)*B^((n:ℝ)-2+η) := (add_mul ..).symm
       _ ≤ _ := boost ((le_max_right ..).trans (le_max_right ..))

end DimensionGrowth
