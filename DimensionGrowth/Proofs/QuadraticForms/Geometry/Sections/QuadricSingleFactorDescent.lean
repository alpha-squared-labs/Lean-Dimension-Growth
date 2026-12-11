/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitSpanDescent
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorSection
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! When the marked span descends, so does its unique exceptional
hyperplane. Its equation cuts out the entire orbit on the original grid. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The common hyperplane of the three radical polars descends with the span. -/
theorem quadricGroundCommonFactor_of_descendedSpan {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    {n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {A J : Submodule (Alg k) (Vec (Alg k) n)} {S H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A (baseSpace S) (baseSpace H) R)
    (width : finrank (Alg k) (baseSpace S)+3=n) (rad : finrank (Alg k) A=3)
    (dim : finrank (Alg k) J+1=n)
    (factor : ∀ a∈A, ∀ x∈J, eval x (polar (geometric F) a)=0) :
    ∃ f : Dual k (Vec k n), baseSpace f.ker=J ∧ f≠0 ∧ S≤f.ker := by
  let g := geometricPlaneAction (K:=k) n
  have eff : effective (geometric F)=n := (effective_baseChange (E:=Alg k) F).trans full
  obtain ⟨j,radical⟩ := normalFlags_commonTransverseMatrix_of_odd F hom (baseSpace H) flag.2.2.1
  have stable (σ : Alg k ≃ₐ[k] Alg k) : extendVec (n:=n) σ.toRingHom '' (J : Set _)=(J : Set _) := by
    have nf := normalFlag_conjugate σ F flag
    rw [geometricPlaneAction_baseSpace,geometricPlaneAction_baseSpace] at nf
    have a : g σ A=A := (radical _ _ _ nf).trans (radical _ _ _ flag).symm
    have van : ∀ d∈A, ∀ x∈g σ J, eval x (polar (geometric F) d)=0 := by
      rw [←a]
      rintro _ ⟨e,he,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (conjugatePolar_eval σ F e y).trans ((congrArg σ (factor e he y hy)).trans σ.map_zero)
    have act : n+2≤effective (geometric F)+finrank (Alg k) A := by omega
    exact congrArg SetLike.coe (quadricRadical_commonHyperplane_unique (hom.map _) A J (g σ J) act dim
      ((geometricPlaneAction_finrank σ J) ▸ dim) factor van)
  let T := planeFieldPoints k J
  have desc : baseSpace T=J := baseSpace_of_galoisStable J stable
  have td : finrank k T+1=n := by rw [←baseSpace_finrank,desc,dim]
  have proper : T≠⊤ := by rintro ht;rw [ht,finrank_top,finrank_fin_fun] at td;omega
  obtain ⟨f,nf,inside⟩ := T.exists_le_ker_of_lt_top proper.lt_top
  have kd := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [finrank_fin_fun] at kd
  have eq : T=f.ker := Submodule.eq_of_le_of_finrank_eq inside (by omega)
  have contain := quadricRadical_factor_contains_flagSpan (hom.map _) eff flag width rad J dim factor flag
  exact ⟨f,eq ▸ desc,nf,fun x hx ↦ inside (contain (Submodule.subset_span ⟨x,hx,rfl⟩))⟩

theorem quadricGroundFactorHyperplane {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {A J : Submodule (Alg k) (Vec (Alg k) n)} {S H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A (baseSpace S) (baseSpace H) 4)
    (width : finrank (Alg k) (baseSpace S)+3=n) (rad : finrank (Alg k) A=3)
    (dim : finrank (Alg k) J+1=n) (off : J≠baseSpace H)
    (factor : ∀ a∈A, ∀ x∈J, eval x (polar (geometric F) a)=0) :
    ∃ f : Dual k (Vec k n), baseSpace f.ker=J ∧ f≠0 ∧ S≤f.ker ∧ f.ker≠H ∧
      {x : Vec k n | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) 4) x}=
        {x | x∉H ∧ f x≠0} := by
  obtain ⟨f,desc,nf,sub⟩ := quadricGroundCommonFactor_of_descendedSpan hom full flag width rad dim factor
  refine ⟨f,desc,nf,sub,fun e ↦ off (desc.symm.trans (congrArg baseSpace e)),?_⟩
  have eq : planeFieldPoints k J = f.ker :=
    desc ▸ planeFieldPoints_extension f.ker
  have stable (σ : Alg k ≃ₐ[k] Alg k) : extendVec (n:=n) σ.toRingHom '' (J : Set _)=(J : Set _) := by
    rw [←desc]
    exact congrArg SetLike.coe (geometricPlaneAction_baseSpace σ f.ker)
  rw [quadricEndpointOpen_eq_factorOrbit hom full A (baseSpace H) J rad dim off factor]
  ext x
  have h (y : Vec k n) : geomGrid (baseSpace H : Set _) y ↔ y∈H := by
    change y∈planeFieldPoints k (baseSpace H) ↔ _
    rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H]
  have fj : geomGrid (J : Set _) x ↔ f x=0 := Iff.of_eq (congrArg (x∈·) eq)
  change (¬geomGrid (baseSpace H : Set _) x ∧ ∀ σ : Alg k ≃ₐ[k] Alg k,
    extendVec (algebraMap k (Alg k)) x∉extendVec σ.toRingHom '' (J : Set _)) ↔ _
  simp only [stable,h,forall_const]
  exact and_congr_right fun _ ↦ fj.not

theorem quadricGroundAnyFactorHyperplane {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {A J : Submodule (Alg k) (Vec (Alg k) n)} {S H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A (baseSpace S) (baseSpace H) 4)
    (width : finrank (Alg k) (baseSpace S)+3=n) (rad : finrank (Alg k) A=3)
    (dim : finrank (Alg k) J+1=n) (factor : ∀ a∈A, ∀ x∈J, eval x (polar (geometric F) a)=0) :
    ∃ f : Dual k (Vec k n), baseSpace f.ker=J ∧ f≠0 ∧ S≤f.ker ∧
      {x : Vec k n | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) 4) x}=
        {x | x∉H ∧ f x≠0} := by
  by_cases same : J=baseSpace H
  · subst J
    have eff : effective (geometric F)=n := (effective_baseChange (E:=Alg k) F).trans full
    have active : n+2≤effective (geometric F)+finrank (Alg k) A := by omega
    have hd : finrank k H + 1=n := by rwa [baseSpace_finrank] at dim
    have proper : H≠⊤ := by rintro h;rw [h,finrank_top,finrank_fin_fun] at hd;omega
    obtain ⟨f,nf,inside⟩ := H.exists_le_ker_of_lt_top proper.lt_top
    have kd := Module.Dual.finrank_ker_add_one_of_ne_zero nf
    rw [finrank_fin_fun] at kd
    have eq : H=f.ker := Submodule.eq_of_le_of_finrank_eq inside (by omega)
    have geom (x : Vec k n) : geomGrid (baseSpace H : Set _) x ↔ x∈H := by
      change x∈planeFieldPoints k (baseSpace H) ↔ _
      rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H]
    refine ⟨f,congrArg baseSpace eq.symm,nf,fun x hx ↦ inside ((geom x).mp
      (flag.2.1 (Submodule.subset_span ⟨x,hx,rfl⟩))),?_⟩
    ext x
    constructor
    · intro on
      have hx := (geom x).not.mp on.1
      exact ⟨hx,fun e ↦ hx (eq ▸ (show x∈f.ker from e))⟩
    · rintro ⟨hx,_⟩
      refine ⟨(geom x).not.mpr hx,?_⟩
      intro W _ _ wd off van
      exact (off (quadricRadical_commonHyperplane_unique (hom.map _) A (baseSpace H) W active dim wd factor van)).elim
  · obtain ⟨f,desc,nf,sub,_,grid⟩ := quadricGroundFactorHyperplane hom full flag width rad dim same factor
    exact ⟨f,desc,nf,sub,grid⟩

end DimensionGrowth
