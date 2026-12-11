/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricTenPhysicalIntrinsic
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointSplitFlagSection
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundFlagRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! At transverse rank four in ten variables, the common-factor test controls
the zero level of the three radical quadrics. The nonzero levels are bounded
with the same order, giving the full fixed-scalar estimate on the marked open. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricTen_rankFour_compatible_card {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (M : Mat k 7) (sym : M.IsSymm) (rank : M.rank=4) (B : Fin 7 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (essential : quadricZeroCentreTangentEssential M B)
    (unfactored : ∀ L : Poly k 3, L.IsHomogeneous 1 → L≠0 →
      ∃ Q∈(quadricRadicalOutputMap M B).range, ¬L ∣ Q)
    (d v : Vec k 7) (p : Vec k 3) (u r : k) (den : u+r≠0) :
    (Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p u r∈M.mulVecLin.range).card
      ≤8*Fintype.card k := by
  let S := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p u r∈M.mulVecLin.range
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with empty | hit
  · simp [empty]
  obtain ⟨w,cap,_⟩ := quadricRegularRadical_levelCard M sym B bh d v p u r den hit
  let V := (quadricRadicalOutputMap M B).range
  have dim : finrank k V+M.rank=7 := quadricRadicalOutput_finrank M B essential
  have qhom := quadricRadicalOutput_homogeneous M B bh
  by_cases live : ∃ Q∈V, eval w Q≠0
  · exact cap.trans (ternaryQuadratic_nonzeroLevel_card V (by omega) qhom w live).1
  · push Not at live
    have zero : {x : Vec k 3 | ∀ Q∈V, eval x Q=eval w Q}={x : Vec k 3 | ∀ Q∈V, eval x Q=0} := by
      ext x
      exact ⟨fun h Q hQ ↦ (h Q hQ).trans (live Q hQ),fun h Q hQ ↦ (h Q hQ).trans (live Q hQ).symm⟩
    have bound : S.card ≤ {x : Vec k 3 | ∀ Q∈V, eval x Q=0}.ncard := zero ▸ cap
    obtain ⟨finite,four⟩ := ternaryQuadrics_regularBase V (by omega) qhom unfactored
    have small := bound.trans (ternaryQuadratic_zeroLevel_card V qhom finite four)
    have q := Fintype.card_pos (α:=k)
    omega

/-- The block radical quadrics inherit the original common-factor test. -/
theorem quadricTen_rankFour_output_unfactored {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 10} (hom : F.IsHomogeneous 3) {H U D : Submodule k (Vec k 10)}
    {A : Submodule (Alg k) (Vec (Alg k) 10)} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 4)
    (ground : normalFlag F D U H 4) (width : finrank k U=7)
    (remaining : ¬quadricDescendedRadicalFactor F A (baseSpace U) 4)
    (E : Vec k 10 ≃ₗ[k] (Vec k 7 × Vec k 3)) (M : Mat k 7) (rank : M.rank=4)
    (B : Fin 7 → Poly k 3) (span : ∀ v,v∈U ↔ (E v).2=0)
    (pair : ∀ x t, eval (E.symm (0,t)) (polar F (E.symm (x,0))) = x ⬝ᵥ quadricZeroCentreOutputs B t)
    (radical : ∀ c, M *ᵥ c=0 → ∀ v∈U, hessian F (E.symm (c,0)) *ᵥ v=0) :
    ∀ L : Poly k 3, L.IsHomogeneous 1 → L≠0 → ∃ Q∈(quadricRadicalOutputMap M B).range, ¬L ∣ Q := by
  let I := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k 7) (Vec k 3))
  have applyI (c) : I c=E.symm (c,0) := rfl
  have into (c : Vec k 7) (hc : c∈M.mulVecLin.ker) : I c∈D := by
    apply (quadricNormalFlag_radicalCriterion hom ground _).mpr
    rw [applyI]
    exact ⟨(span _).mpr (by simp),radical c hc⟩
  have dimD : finrank k D+4=7 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,dimD⟩ := ground
    exact dimD.trans width
  have dimA : finrank (Alg k) A+4=7 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,dimA⟩ := flag
    rwa [baseSpace_finrank,width] at dimA
  have radExt : baseSpace D=A := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [baseSpace_finrank];omega)
    apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,rfl⟩
    exact groundHessian_mem_radical hom flag (ground.1 hc) (normalFlag_radicalHessian hom ground hc)
  have radMap : M.mulVecLin.ker.map I=D := by
    have inj : Function.Injective I := fun c d h ↦ congrArg Prod.fst (E.symm.injective h)
    have dim := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun,rank] at dim
    have dimKer : finrank k M.mulVecLin.ker=3 :=
      Nat.add_left_cancel (show 4+finrank k M.mulVecLin.ker=4+3 from dim)
    have dimD' : finrank k D=3 := Nat.add_right_cancel dimD
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨c,hc,rfl⟩
      exact into c hc
    · rw [←(Submodule.equivMapOfInjective I inj M.mulVecLin.ker).finrank_eq,dimKer,dimD']
  intro L lin ne
  by_contra! divides
  obtain ⟨a,rfl⟩ := homogeneous_one lin
  have na : a≠0 := by rintro rfl; apply ne; simp [linForm]
  let g := dotProductEquiv k (Fin 3) a
  let f := g.comp ((LinearMap.snd k (Vec k 7) (Vec k 3)).comp E.toLinearMap)
  have nf : f≠0 := by
    intro eq
    have ng : g≠0 := (dotProductEquiv k (Fin 3)).map_ne_zero_iff.mpr na
    apply ng
    apply LinearMap.ext
    intro t
    change g t=0
    have van := DFunLike.congr_fun eq (E.symm (0,t))
    simpa [f] using van
  have sub : D≤f.ker := by
    intro c hc
    change g (E c).2=0
    rw [(span c).mp (ground.1 hc),map_zero]
  have vanish (c : Vec k 10) (hc : c∈D) (y : Vec k 10) (hy : y∈f.ker) :
      eval y (polar F c)=0 := by
    obtain ⟨b,hb,rfl⟩ := show c∈M.mulVecLin.ker.map I from radMap.symm ▸ hc
    let t := (E y).2
    let p := E.symm (0,t)
    let s := E.symm ((E y).1,0)
    have decomp : p+s=y := by rw [←map_add]; simp [t]
    have hs : s∈U := (span s).mpr (by simp [s])
    have shift : eval y (polar F (I b))=eval p (polar F (I b)) := by
      have kill := radical b hb s hs
      rw [←applyI] at kill
      have value (x : Vec k 10) : x ⬝ᵥ hessian F (I b) *ᵥ x = 2*eval x (polar F (I b)) := by
        rw [←cubicHessianMap_apply hom]
        exact (quadricHessian_spec (cubicPolar_homogeneous hom _)).2.2 x
      apply mul_left_cancel₀ (NeZero.ne (2:k))
      rw [←value,←value,←decomp,mulVec_add,kill,add_zero,add_dotProduct,
        (hessian_isSymm F (I b)).dotProduct_mulVec_comm (x:=s),kill,dotProduct_zero,add_zero]
    let P := quadricRadicalOutputMap M B ⟨b,hb⟩
    obtain ⟨Q,hQ⟩ := divides P ⟨_,rfl⟩
    have zero : eval t (linForm a)=0 := by
      change g t=0 at hy
      simpa [linForm,dotProduct,g] using hy
    rw [shift,show I b=E.symm (b,0) from rfl,show p=E.symm (0,t) from rfl,pair,
      ←quadricRadicalOutput_eval M B ⟨b,hb⟩,show quadricRadicalOutputMap M B ⟨b,hb⟩=P from rfl,hQ,map_mul,zero,zero_mul]
  apply remaining
  have dimJ := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [Module.finrank_fin_fun] at dimJ
  refine ⟨⟨U,rfl⟩,rfl,by omega,baseSpace f.ker,by rwa [baseSpace_finrank],?_⟩
  intro c hc y hy
  by_contra nz
  obtain ⟨b,hb,x,hx,live⟩ := normalFlag_positive_ground hom sub ⟨c,radExt.symm ▸ hc,y,hy,nz⟩
  exact live (vanish b hb x hx)

theorem quadricTen_rankFour_descended (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    quadricTenDescendedTable (·=4) := by
  obtain ⟨K,a,p,kp,rows⟩ := quadricTen_blockRows_of_fibreCount projection gauss
  obtain ⟨b,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 10 10 a
  refine ⟨K,b,p,?_⟩
  intro k _ _ _ _ _ char size F hom full H U A R flag width positive rank remaining ψ nt
  subst R
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  have pos := normalFlag_positive_ground hom ground.2.1 positive
  obtain ⟨E,M,B,C,sym,rk,bh,_,span,hyper,model,pair,radical⟩ := normalFlag_quadricBlockFrame_radical (N:=7) hom ground width
  let L := E.trans (splitEndpointCoordinates k 7 3).symm
  let G := linearPullback L.symm.toLinearMap F
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have eff : effective G=10 := le_antisymm (effective_le_variables G)
    (full.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have cub := homogeneous_linearPullback L.symm.toLinearMap hom
  have std (x t) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun u ↦ eval u C) x t := by
    rw [show G=_ from rfl,eval_linearPullback]
    have inv : L.symm (Fin.append x t)=E.symm (x,t) := by
      change E.symm ((splitEndpointCoordinates k 7 3) ((splitEndpointCoordinates k 7 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    exact inv ▸ model x t
  have ess := quadricZeroCentre_tangentEssential_of_effective size G cub eff M sym B _ std
  have noFactor := quadricTen_rankFour_output_unfactored hom flag ground width remaining E M rk B span pair radical
  have cap (d v : Vec k 7) (s : Vec k 3) (u r : k) (den : u+r≠0) :
      ((Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t s u r∈M.mulVecLin.range).card:ℝ)
        ≤8*residueSize k^((M.rank:ℝ)/2-1) := by
    rw [rk,show ((4:ℕ):ℝ)/2-1=1 from by norm_num,Real.rpow_one]
    change _≤8*(Fintype.card k:ℝ)
    exact_mod_cast quadricTen_rankFour_compatible_card M sym rk B bh ess noFactor d v s u r den
  have table := rows k char size G cub eff M sym B bh (blockOutput_positive hom ground pos E B span hyper pair) cap _ std ψ nt
  let mask := {y : Vec k 10 | (back (m:=7) y : Vec k 3) 0≠0}
  let keep := fun (_ _ : Vec k 10) (a r : k) ↦ a*r*(a+r)≠0
  have bound := lift k L.toLinearMap L.surjective ψ nt G mask ∅ keep K kp (by simpa [mask,keep] using table)
  have preimage : {x | x∉H}=L ⁻¹' mask := by
    ext x
    change (x∉H) ↔ (Fin.append (E x).1 (E x).2) ((0 : Fin 3).natAdd 7)≠0
    rw [Fin.append_right,hyper]
  rw [preimage]
  apply bound.of_norm_le
  intro z
  rw [←eq]
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone,keep]

end DimensionGrowth
