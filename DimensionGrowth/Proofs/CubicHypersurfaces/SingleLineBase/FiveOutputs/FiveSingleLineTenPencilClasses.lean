/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineLowPencilCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTwoMultipliers
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionSecondPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteSquareSpace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilSplitImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolarCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRankTwoMembers
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree

/-! For the classes of a fixed four-space the difference directions may
belong to a different, higher-height space. Only the enclosing four-space
enters the cost of the class representatives. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem pencilMemberList {K : Type} [Field K] [NumberField K] {F : Poly K 10}
    (hom : F.IsHomogeneous 3) (V : Submodule K (Vec K 10)) (inside : kernelSpace F≤V)
    (rank : directionalRank F V≤2) :
    ∃ E : Finset (Poly K 10), E.card≤4 ∧ (∀ e∈E,e.IsHomogeneous 2 ∧ e≠0) ∧
      ∀ h∈V,h∉vertex F → Irreducible (polar F h) ∨
        (2≤effective (polar F h) ∧ ∀ z∈V,effective (polar F z)≤2) ∨
        ∃ e∈E,∃ a : K,a≠0 ∧ polar F h=a • e := by
  classical
  by_cases pair : directionalRank F V=2
  · by_cases regular : ∃ v∈V,3≤effective (polar F v)
    · obtain ⟨E,size,forms,all⟩ := smallRadical_minorQuadrics hom V (by decide : 0<3) pair regular
      refine ⟨E,size,forms,?_⟩
      intro h hv nv
      exact (all h hv nv).elim (fun high ↦ Or.inl ((quadratic_geoForm_of_threeEffective
        (cubicPolar_homogeneous hom h) high).irreducible)) (fun member ↦ Or.inr (Or.inr member))
    have dims := smallRadical_polarRank F V inside
    have rankF : effective F+finrank K (kernelSpace F)=10 := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
    obtain ⟨h,hv,high⟩ := normalFlag_radical_rankTwo hom V (by omega)
    rw [←cubicHessianMap_apply hom] at high
    obtain ⟨E,size,forms,all⟩ := smallRadical_minorQuadrics hom V (by decide : 0<2) pair
      ⟨h,hv,(quadricHessian_rank_effective (cubicPolar_homogeneous hom h)) ▸ high⟩
    refine ⟨E,by omega,forms,?_⟩
    intro z hz nz
    refine Or.inr ((all z hz nz).imp (fun active ↦ ⟨active,?_⟩) id)
    intro t ht
    by_contra! three
    exact regular ⟨t,ht,three⟩
  by_cases live : ∃ u∈V,u∉vertex F
  · obtain ⟨u,hu,nu⟩ := live
    let W := Submodule.span K ((polar F) '' (V:Set _))
    let : Module.Finite K W := polarSpanFinite F V
    let p : W := ⟨polar F u,Submodule.subset_span ⟨u,hu,rfl⟩⟩
    have np : p≠0 := fun e ↦ nu (congrArg Subtype.val e)
    have dim : finrank K W=1 := by
      have pos : 0<finrank K W := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨p,np⟩
      change finrank K W≤2 at rank
      change ¬finrank K W=2 at pair
      omega
    refine ⟨{p.val},by simp,by simpa using And.intro (show p.val.IsHomogeneous 2 from cubicPolar_homogeneous hom u) np,?_⟩
    intro h hv nv
    let z : W := ⟨polar F h,Submodule.subset_span ⟨h,hv,rfl⟩⟩
    obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' p np).mp dim z
    have scalar : a • p.val=polar F h := congrArg Subtype.val ha
    exact Or.inr (Or.inr ⟨p.val,Finset.mem_singleton_self _,a,fun zero ↦ nv (by change polar F h=0;rw [←scalar,zero,zero_smul]),scalar.symm⟩)
  exact ⟨∅,by simp,by simp,fun h hv nv ↦ (live ⟨h,hv,nv⟩).elim⟩

private theorem pencilFactor_rank {K : Type} [Field K] [NumberField K] {F : Poly K 10}
    (V : Submodule K (Vec K 10)) (a : Vec K 10) (na : a≠0) (L : V →ₗ[K] Vec K 10)
    (factor : ∀ v : V,polar F v.val=linForm a*linForm (L v)) :
    finrank K L.range=directionalRank F V := by
  let B := Fintype.linearCombination K (fun i ↦ pderiv i F)
  let P := B.comp V.subtype
  have inject (v : Vec K 10) (zero : linForm v=0) : v=0 := by
    funext i
    simpa [pderiv_linForm] using congrArg (pderiv i) zero
  have ker : P.ker=L.ker := by
    ext v
    change polar F v.val=0 ↔ L v=0
    rw [factor]
    exact ⟨fun z ↦ inject _ ((mul_eq_zero.mp z).resolve_left (fun eq ↦ na (inject a eq))),
      fun z ↦ by simp [z,linForm]⟩
  have left := P.finrank_range_add_finrank_ker
  have right := L.finrank_range_add_finrank_ker
  rw [ker] at left
  have r : finrank K P.range=directionalRank F V := by
    rw [show P=B.comp V.subtype from rfl,LinearMap.range_comp,V.range_subtype,←Submodule.span_eq V,Submodule.map_span]
    rw [Submodule.span_eq];rfl
  omega

/-- Count the original classes whose attained difference span lies in one
pencil, even when its own Plücker height exceeds the class budget. -/
theorem tenPolarPencil_classCount (K : Type) [Field K] [NumberField K] (D η : ℝ) (du : 1≤D) (ep : 0<η) :
    ∃ C>0,∀ (F : Poly K 10) (S V : Submodule K (Vec K 10)) (B : ℝ), geoForm 3 F → singularCodim F 3 →
      2≤B → coeffHeight F≤B → shortFree F ((2:ℝ)^finrank ℚ K*B) → finrank K S=4 →
      planeHeight S≤D*B^2 → (S:Set _)⊆singularCone F → V≤S → kernelSpace F≤V → directionalRank F V≤2 →
      CardBound (polarClassPointsIn S V (zeroBox F B)) (C*B^((10:ℝ)-2+η)) := by
  classical
  let R := (2:ℝ)^finrank ℚ K
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  obtain ⟨a,ap,normalHeight⟩ := cubicPolarFactor_normalHeight K 10 (by decide)
  let E := max D (max 2 (a*R))
  have dE : D≤E := le_max_left ..
  have eu := du.trans dE
  obtain ⟨t,tp,common⟩ := commonFactor_twoMultiplierClassPoints K 10 (by decide) E η eu ep
  obtain ⟨q,hq,cut⟩ := cubicQuadric_zeroBox K 10
  obtain ⟨d,hd,nonsplit⟩ := smallRadical_nonsplitPolarImage latticeMinima K 10 η ep
  obtain ⟨k,_,properCount⟩ := smallRadical_splitPolarProperImage latticeMinima divisibilityOnFlag K 10 (by decide) D η du ep
  obtain ⟨s,_,split⟩ := pencilRadical_splitImage latticeMinima divisibilityOnFlag K 10 (by decide) D η du ep
  obtain ⟨I,ip,reps⟩ := pencilRoot_singletons K 10 D η du ep
  let c := max d (max k s)
  obtain ⟨g,hg,sum⟩ := shortPolarClassDifferences_of_injectiveSubsets latticeMinima K 10 I c η ip (hd.trans_le (le_max_left ..))
  let C := max I (max t (4*q+g))
  refine ⟨C,ip.trans_le (le_max_left ..),?_⟩
  intro F S V B geo cod two coeff free sd price sing sub inside rank
  let Z := polarClassPointsIn S V (zeroBox F B)
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have grow : B≤R*B := le_mul_of_one_le_left bp.le ro
  have shorter : shortFree F B := fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans grow⟩
  have fh {e : ℝ} (he : 1≤e) : coeffHeight F≤e*B^e := coeff.trans (((Real.rpow_one B).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le bo he)).trans (le_mul_of_one_le_left (Real.rpow_nonneg bp.le _) he))
  have price' : planeHeight S≤D*B^(finrank K S-2) := by simpa [sd] using price
  have dif {x y : Vec K 10} (hx : x∈Z) (hy : y∈Z) (same : x-y∈S) : x-y∈V :=
    hy.2 (Submodule.subset_span ⟨x,⟨hx.1,by apply sub_eq_zero.mp;rw [←map_sub];exact (Submodule.Quotient.mk_eq_zero S).mpr same⟩,rfl⟩)
  have boost {b : ℝ} (le : b≤C) := mul_le_mul_of_nonneg_right le (Real.rpow_nonneg bp.le ((10:ℝ)-2+η))
  by_cases live : ∃ h∈V,h∈integralBox K 10 (R*B) ∧ h∉vertex F
  · obtain ⟨h,hv,sh,nv⟩ := live
    by_cases invariant : ∃ H,invariantSection F H V
    · obtain ⟨H,inv⟩ := invariant
      obtain ⟨a',na,ker,_⟩ := hyperplane_normal_height H inv.1
      obtain ⟨L,factor⟩ := invariantSection_polarFactorMap geo.1 inv a' na ker
      have bound := normalHeight F a' h (R*B) geo.1 na ((factor ⟨h,hv⟩) ▸ dvd_mul_right ..) nv (bo.trans grow) sh
      have cost : Height.mulHeight a'≤E*B^E := bound.trans (calc
        a*coeffHeight F*(R*B) ≤ a*B*(R*B) := by gcongr
        _ = (a*R)*B^(2:ℝ) := by rw [Real.rpow_two];ring
        _ ≤ E*B^E := mul_le_mul ((le_max_right ..).trans (le_max_right ..)) (Real.rpow_le_rpow_of_exponent_le bo
          ((le_max_left ..).trans (le_max_right ..))) (Real.rpow_nonneg bp.le _) (zero_le_one.trans eu))
      exact (common F S V a' L B (zeroBox F B) geo cod two shorter (fh eu) Set.Subset.rfl sing (by omega)
        (price'.trans (mul_le_mul_of_nonneg_right dE (pow_nonneg bp.le _))) sub na cost factor
        ((pencilFactor_rank V a' na L factor).le.trans rank)).weaken (boost ((le_max_left ..).trans (le_max_right ..)))
    obtain ⟨list,card,good,members⟩ := pencilMemberList geo.1 V inside rank
    let bad := {x∈zeroBox F B | ∃ e∈list,eval x e=0}
    let X := {x∈Z | ∀ e∈list,eval x e≠0}
    have cuts : CardBound bad (4*(q*B^((10:ℝ)-2))) := by
      apply cardBound_of_set_cover (I:=(list : Set (Poly K 10))) (a:=4)
        ⟨list.finite_toSet,by rw [Set.ncard_coe_finset];exact_mod_cast card⟩ bad (fun e ↦ {x∈zeroBox F B | eval x e.val=0})
      · rintro x ⟨hx,e,he,h⟩;exact ⟨⟨e,he⟩,hx,h⟩
      · positivity
      · intro e;exact cut F _ B geo (good _ e.property).1 (good _ e.property).2 bo
    let U := integralBoxSpan V (R*B)
    have rest : CardBound X (g*B^((10:ℝ)-2+η)) := by
      apply sum F S V B X (fun v ↦ v∉vertex F) geo.1 bo shorter sing sub (fun _ hx ↦ hx.1.1)
        (fun T within inj ↦ reps S B T bo (by omega) price' (fun _ hx ↦ (within hx).1.1.1) inj)
        (fun _ hx _ hy same nz ↦ ⟨dif hx.1 hy.1 same,nz⟩)
      intro v vv short nv
      let Z' := {x∈X | eval x (polar F v)=0}
      have weight {z : ℝ} (le : z≤c) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (show 0 < planeHeight U from Height.mulHeight_pos _).le)
        (Real.rpow_nonneg bp.le ((10:ℝ)-finrank K U-2+η))
      have singular : (V:Set _)⊆singularCone F := fun x hx ↦ sing (sub hx)
      rcases members v vv nv with irr | ⟨high,low⟩ | ⟨e,he,scalar,nz,eq⟩
      · exact (nonsplit F V U B X v geo.1 singular (integralBoxSpan_le ..) vv irr two (fun _ hx ↦ hx.1.1.1)).weaken
          (weight (le_max_left ..))
      · by_cases irr : Irreducible (polar F v)
        · exact (nonsplit F V U B X v geo.1 singular (integralBoxSpan_le ..) vv irr two (fun _ hx ↦ hx.1.1.1)).weaken
            (weight (le_max_left ..))
        obtain ⟨l,r,nl,nr,factor,diff⟩ := rankTwoQuadric_distinctFactors (cubicPolar_homogeneous geo.1 v) nv irr high
        let W := (dotProductEquiv K _ l).ker ⊓ (dotProductEquiv K _ r).ker
        have mx (z : Vec K 10) (hz : z∈V) := (low z hz).trans high
        have subset : Z'⊆{x∈zeroBox F B | eval x (polar F v)=0} := fun _ hx ↦ ⟨hx.1.1.1,hx.2⟩
        by_cases proper : ∃ x∈W,eval x F≠0
        · exact ((properCount F V v l r B geo.1 two (fh du) singular vv short nv factor nl nr mx diff proper).subset
            (Set.image_mono subset)).weaken (weight ((le_max_left ..).trans (le_max_right ..)))
        obtain ⟨wd,alt⟩ := smallRankSplit_traceAlternative geo.1 V singular low vv high l r nl nr factor diff
        push Not at proper
        exact ((split F W V v l r B geo.1 two (fh du) wd proper (singularCodimThree_detectsTransversals geo cod W wd proper)
          (alt.resolve_left invariant) vv nv short high nl nr factor).subset (Set.image_mono subset)).weaken
          (weight ((le_max_right ..).trans (le_max_right ..)))
      · have empty : Z'=∅ := Set.eq_empty_iff_forall_notMem.mpr (by
          rintro x ⟨hx,van⟩
          rw [eq,smul_eq_C_mul,map_mul,eval_C] at van
          exact hx.2 e he ((mul_eq_zero.mp van).resolve_left nz))
        change CardBound (U.mkQ '' Z') _
        rw [empty,Set.image_empty]
        refine ⟨Set.finite_empty,?_⟩
        rw [Set.ncard_empty,Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (hd.le.trans (le_max_left ..)) (Height.mulHeight_pos _).le) (Real.rpow_nonneg bp.le _)
    have total := (cuts.union rest).subset (S:=Z) (by
      intro x hx;by_cases badx : ∃ e∈list,eval x e=0
      · exact Or.inl ⟨hx.1,badx⟩
      · exact Or.inr ⟨hx,fun e he z ↦ badx ⟨e,he,z⟩⟩)
    apply total.weaken
    calc _ ≤ 4*(q*B^((10:ℝ)-2+η))+g*B^((10:ℝ)-2+η) := by gcongr;linarith
         _ = (4*q+g)*B^((10:ℝ)-2+η) := by ring
         _ ≤ _ := boost ((le_max_right ..).trans (le_max_right ..))
  · apply (reps S B Z bo (by omega) price' (fun _ hx ↦ hx.1.1) ?_).weaken (boost (le_max_left ..))
    intro x hx y hy eq
    have same : x-y∈S := (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x y).trans (sub_eq_zero.mpr eq))
    have sh := integralDifference_mem bp.le hx.1.1 hy.1.1
    exact sub_eq_zero.mp (free _ ⟨by by_contra nv;exact live ⟨_,dif hx hy same,sh,nv⟩,sh⟩)

end DimensionGrowth
