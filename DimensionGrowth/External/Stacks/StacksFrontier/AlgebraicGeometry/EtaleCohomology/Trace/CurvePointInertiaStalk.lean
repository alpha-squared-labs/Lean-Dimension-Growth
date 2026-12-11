/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LocalInvariantsInjectionInputs
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurvePointInertiaGeometry
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineOpenCurve
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.StrictHenselizationGaloisInvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationSize
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationDiscreteValuation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.EtaleLocalRingBaseChange
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.CurvePointInertia
public import StacksFrontier.RingTheory.Invariant.StrictHenselizationInertiaEmbedding

/-!
# `H⁰_loc` at a missing point of a curve is the module of inertia invariants

Let `W` be an open subscheme of the affine line over `k`, `j : V ⟶ W` an open immersion, `y` a
closed point of `W` outside `V`, and `ℱ` the `ℓ`-adic sheaf on `V` of an integral continuous
representation `ρ₀ : π₁(V, x̄) → GL_r(ℤ_ℓ)`. The stalk at `ȳ` of `j_*` of each level of `ℱ`
embeds `ℤ_ℓ`-semilinearly into `(ℤ/ℓⁿ⁺¹)^r`, compatibly with the transition maps, the
intertwiners of `ρ₀` and the geometric Frobenius, and the images contain the reductions of the
vectors of `ℤ_ℓ^r` fixed by the inertia at `y`.

## Main results

* `Stacks.EtaleCohomology.curvePointInertiaStalkInput`: the statement
  `Stacks.EtaleCohomology.CurvePointInertiaStalkInput`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open AlgebraicGeometry.Scheme IsLocalRing
open scoped Pointwise Matrix

universe u

namespace Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  GeometricPoint.residueFieldAlgebra

/-- Ring homomorphisms whose induced maps on spectra satisfy a commutation relation satisfy
the reversed relation pointwise. -/
private theorem comp_apply_eq_of_specMap_comp_eq.{v} {R S S' T : CommRingCat.{v}} (f : R ⟶ S)
    (g : S ⟶ T) (f' : R ⟶ S') (g' : S' ⟶ T)
    (h : Spec.map g ≫ Spec.map f = Spec.map g' ≫ Spec.map f') (x : R) :
    g.hom (f.hom x) = g'.hom (f'.hom x) :=
  congrArg (fun φ => φ.hom x)
    (Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp]; exact h) : f ≫ g = f' ≫ g')

/-- The stalk at a missing point of `j_*` of the levels of the `ℓ`-adic sheaf of an integral
representation `ρ₀` is the module of inertia invariants, in the sense of
`Stacks.EtaleCohomology.CurvePointInertiaStalkInput`. -/
theorem curvePointInertiaStalkInput : CurvePointInertiaStalkInput.{u} := by
  intro B V ℓ i1 i2 i3 i4 i5 i6 i7 i8 k i9 i10 f i11 i12 i13 i14 kbar i15 i16 i17 i18 p i19
    i20 hℓp W fW i21 i22 i23 i24 eW i25 heW jW i26 hjW y hyc hyV hy L Ω i27 i28 i29 i30 i31
    i32 i33 i34 i35 A i36 i37 i38 i39 i40 i41 i42 i43 eA hA P i44 Fr hFr r ρ₀ hρ₀ i45
    x ℱ stalk D
  let s : GeometricPoint W.obj := Stacks.Frobenius.geometricPointAt W.obj y
  have hcy : s.hom (closedPoint s.residueField) = y :=
    (congrArg (fun z => s.hom z) (Subsingleton.elim (closedPoint s.residueField) _)).trans
      (Stacks.Frobenius.geometricPointAt_liesOver W.obj y)
  let eAc : A ≃+* W.obj.presheaf.stalk (s.hom (closedPoint s.residueField)) :=
    eA.trans (W.obj.presheaf.stalkCongr (Inseparable.of_eq hcy.symm)).commRingCatIsoToRingEquiv
  have : IsDomain (W.obj.presheaf.stalk (s.hom (closedPoint s.residueField))) :=
    Function.Injective.isDomain (eAc.symm : _ →+* A) eAc.symm.injective
  have : IsDiscreteValuationRing (W.obj.presheaf.stalk (s.hom (closedPoint s.residueField))) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eAc
  have : Nonempty W.obj := ⟨y⟩
  have : IrreducibleSpace W.obj := irreducibleSpace_of_isOpenImmersion_affineLine eW
  have hcV : s.hom (closedPoint s.residueField) ∉ Set.range jW.base := by rwa [hcy]
  have : IsNoetherianRing (W.obj.presheaf.stalk (s.hom (closedPoint s.residueField))) :=
    PrincipalIdealRing.isNoetherianRing
  have : QuasiCompact jW := quasiCompact_of_noetherianSpace_source jW
  obtain ⟨hHdom, hHdvr⟩ := @isDomain_and_isDiscreteValuationRing_etaleLocalRing B W.obj W.property s
    inferInstance inferInstance inferInstance
  obtain ⟨ϖ, hϖ, e, he, -⟩ := @exists_directImageStalkIso_localizationAway B W.obj W.property s
    inferInstance inferInstance inferInstance inferInstance V.obj jW inferInstance inferInstance
    ⟨genericPoint V.obj⟩ hcV
    ((sheafCompose _ (forget (ModuleCat.{u + 1} ℤ_[ℓ]))).obj
      (padicLevelMathlib B V x ρ₀ hρ₀ 0))
  have hfr : IsFractionRing (etaleLocalRing B W.obj W.property s) (Localization.Away ϖ) :=
    isFractionRing_localizationAway_of_irreducible (etaleLocalRing B W.obj W.property s) hϖ
  let : Field (Localization.Away ϖ) := IsFractionRing.toField (etaleLocalRing B W.obj W.property s)
  have hKc : B.Contains (Spec (.of (Localization.Away ϖ))) :=
    (Scheme.size_congr e).symm.trans_lt (Scheme.size_pullback_lt jW
      (strictHenselizationToBase B W.obj W.property s) V.property
          (contains_strictHenselization B W.obj W.property s))
  let g : B.obj (Spec (.of (Localization.Away ϖ))) hKc ⟶ V :=
    ObjectProperty.homMk (e.inv ≫ pullback.fst jW (strictHenselizationToBase B W.obj W.property s))
  have hg : B.inclusion.map g =
      e.inv ≫ pullback.fst jW (strictHenselizationToBase B W.obj W.property s) :=
    rfl
  let : Algebra (W.obj.presheaf.stalk (s.hom (closedPoint s.residueField)))
      (etaleLocalRing B W.obj W.property s) := etaleLocalRingAlgebra B W.obj W.property s
  have : IsLocalHom (algebraMap (W.obj.presheaf.stalk (s.hom (closedPoint s.residueField)))
      (etaleLocalRing B W.obj W.property s)) :=
    isLocalHom_algebraMap_etaleLocalRing B W.obj W.property s
  let : Algebra A (etaleLocalRing B W.obj W.property s) :=
    ((algebraMap (W.obj.presheaf.stalk (s.hom (closedPoint s.residueField)))
      (etaleLocalRing B W.obj W.property s)).comp eAc.toRingHom).toAlgebra
  have halgH : ∀ a : A, algebraMap A (etaleLocalRing B W.obj W.property s) a =
      algebraMap (W.obj.presheaf.stalk (s.hom (closedPoint s.residueField)))
        (etaleLocalRing B W.obj W.property s) (eAc a) := fun _ => rfl
  have : IsLocalHom (algebraMap A (etaleLocalRing B W.obj W.property s)) := ⟨fun a ha => by
    rw [halgH] at ha
    exact (isUnit_map_iff eAc a).mp (isUnit_of_map_unit _ _ ha)⟩
  have hInd : StacksDraft.IndEtale A (etaleLocalRing B W.obj W.property s) :=
    StacksDraft.indEtale_of_equiv eAc.symm (RingEquiv.refl (etaleLocalRing B W.obj W.property s))
      (fun a => by
        rw [halgH, RingEquiv.apply_symm_apply]
        rfl)
      (indEtale_etaleLocalRing B W.obj W.property s)
  have : IsSepClosure (ResidueField A) (ResidueField (etaleLocalRing B W.obj W.property s)) := by
    have hsc := isSepClosure_residueField_etaleLocalRing B W.obj W.property s
    have he1 : (algebraMap (ResidueField A)
          (ResidueField (etaleLocalRing B W.obj W.property s))).comp
        ((ResidueField.mapEquiv eAc).symm : ResidueField (W.obj.presheaf.stalk
          (s.hom (closedPoint s.residueField))) →+* ResidueField A) =
        ((RingEquiv.refl (ResidueField (etaleLocalRing B W.obj W.property s))) :
          ResidueField (etaleLocalRing B W.obj W.property s) →+* _).comp
          (algebraMap (ResidueField (W.obj.presheaf.stalk (s.hom (closedPoint s.residueField))))
            (ResidueField (etaleLocalRing B W.obj W.property s))) := by
      refine RingHom.ext fun z => ?_
      obtain ⟨a, rfl⟩ := residue_surjective z
      have h1 : (ResidueField.mapEquiv eAc).symm (residue _ a) = residue A (eAc.symm a) :=
        ResidueField.map_residue _ _
      simp only [RingHom.comp_apply, RingHom.coe_coe, h1, ResidueField.algebraMap_residue,
        RingEquiv.refl_apply, halgH, RingEquiv.apply_symm_apply]
    exact ⟨hsc.sep_closed, @Algebra.IsSeparable.of_equiv_equiv _ _ _ _ _ _ _ _ _ _
      (ResidueField.mapEquiv eAc).symm (RingEquiv.refl _) he1 hsc.separable⟩
  have : IsSepClosed L := IsSepClosure.sep_closed (V.obj.residueField (genericPoint V.obj))
  have hGal : IsGalois (V.obj.residueField (genericPoint V.obj)) L := IsSepClosure.isGalois
  have hNor : Normal (V.obj.residueField (genericPoint V.obj)) L := hGal.to_normal
  have : P.LiesOver (maximalIdeal A) :=
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A P)).symm⟩
  let Φ : (etaleLocalRing B W.obj W.property s) ≃ₐ[A]
      IsIntegralClosure.inertiaInvariants A (V.obj.residueField (genericPoint V.obj)) L P :=
    Classical.choice (IsIntegralClosure.nonempty_algEquiv_inertiaInvariants_of_indEtale A
      (V.obj.residueField (genericPoint V.obj)) L P (etaleLocalRing B W.obj W.property s) hInd)
  obtain ⟨ι, hιH, hιrange⟩ :=
    IsIntegralClosure.exists_ringHom_fractionRing_range_eq_inertiaFixedField A
      (V.obj.residueField (genericPoint V.obj)) L P (etaleLocalRing B W.obj W.property s) Φ
      (Localization.Away ϖ)
  let ι' : Localization.Away ϖ →+* Ω := (algebraMap L Ω).comp ι
  have hΦA : ∀ a : A, ((Φ (algebraMap A (etaleLocalRing B W.obj W.property s) a) :
      IsIntegralClosure.localizedSubring P) : L) = algebraMap A L a := fun a => by
    rw [Φ.commutes]
    exact IsIntegralClosure.coe_algebraMap_inertiaInvariants A
      (V.obj.residueField (genericPoint V.obj)) L P a
  have hι'A : ∀ a : A, ι' (algebraMap (etaleLocalRing B W.obj W.property s) (Localization.Away ϖ)
      (algebraMap A (etaleLocalRing B W.obj W.property s) a)) =
      algebraMap (V.obj.residueField (genericPoint V.obj)) Ω
        (algebraMap A (V.obj.residueField (genericPoint V.obj)) a) := fun a => by
    simp only [ι', RingHom.comp_apply, hιH, hΦA]
    rw [IsScalarTower.algebraMap_apply A (V.obj.residueField (genericPoint V.obj)) L,
      ← IsScalarTower.algebraMap_apply (V.obj.residueField (genericPoint V.obj)) L Ω]
  let gA : A →+* Localization.Away ϖ := (algebraMap (etaleLocalRing B W.obj W.property s)
    (Localization.Away ϖ)).comp (algebraMap A (etaleLocalRing B W.obj W.property s))
  have hgA : Function.Injective gA := by
    intro a b hab
    have h := congrArg ι' hab
    simp only [gA, RingHom.comp_apply, hι'A] at h
    exact IsFractionRing.injective A (V.obj.residueField (genericPoint V.obj))
      ((algebraMap (V.obj.residueField (genericPoint V.obj)) Ω).injective h)
  let γ : V.obj.residueField (genericPoint V.obj) →+* Localization.Away ϖ :=
    IsFractionRing.lift (A := A) hgA
  have hγ : ι'.comp γ = algebraMap (V.obj.residueField (genericPoint V.obj)) Ω := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply, γ, IsFractionRing.lift_algebraMap, gA]
    exact hι'A a
  have halg : let := ι'.toAlgebra; Algebra.IsAlgebraic (Localization.Away ϖ) Ω := by
    let : Algebra (Localization.Away ϖ) Ω := ι'.toAlgebra
    let : Algebra (V.obj.residueField (genericPoint V.obj)) (Localization.Away ϖ) := γ.toAlgebra
    have : IsScalarTower (V.obj.residueField (genericPoint V.obj)) (Localization.Away ϖ) Ω :=
      IsScalarTower.of_algebraMap_eq fun z => (RingHom.congr_fun hγ z).symm
    exact Algebra.IsAlgebraic.tower_top (K := V.obj.residueField (genericPoint V.obj))
      (L := Localization.Away ϖ)
  let t : GeometricPoint (Spec (.of (Localization.Away ϖ))) :=
    ⟨Ω, Spec.map (CommRingCat.ofHom ι')⟩
  have ht : t.IsAlgebraic := isAlgebraic_specMap_geometricPoint ι' halg
  have hc' : jW.base (genericPoint V.obj) ⤳ s.hom (closedPoint s.residueField) := by
    rwa [hcy]
  have hcomp : (W.obj.presheaf.stalkCongr (Inseparable.of_eq hcy.symm)).hom ≫
      curveLocalRingToFunctionField jW hc' = curveLocalRingToFunctionField jW hy := by
    simp only [curveLocalRingToFunctionField, TopCat.Presheaf.stalkCongr_hom]
    exact TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _
  have hring : ∀ r, ι' (algebraMap (etaleLocalRing B W.obj W.property s) (Localization.Away ϖ)
      (structureSheafStalkFromLocalRing B W.obj W.property s r)) =
      (CommRingCat.ofHom (algebraMap (V.obj.residueField (genericPoint V.obj)) Ω)).hom
        ((curveLocalRingToFunctionField jW hc').hom r) := by
    intro r
    obtain ⟨a, rfl⟩ := eAc.surjective r
    have h1 := congrArg (fun φ => φ.hom (eA a)) hcomp
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    change ι' (algebraMap (etaleLocalRing B W.obj W.property s) (Localization.Away ϖ)
      (algebraMap A (etaleLocalRing B W.obj W.property s) a)) = _
    rw [hι'A, hA a]
    exact congrArg _ h1.symm
  have hxg : t.hom ≫ B.inclusion.map g = x.hom := by
    rw [hg]
    exact specMap_comp_inv_fst_eq_of_ringHom jW hc' (structureSheafStalkFromLocalRing B W.obj
        W.property s)
      (strictHenselizationToBase B W.obj W.property s) rfl e he ι'
      (CommRingCat.ofHom (algebraMap (V.obj.residueField (genericPoint V.obj)) Ω)) hring
  have : ConnectedSpace (B.inclusion.obj V) := i6
  let : Algebra ((Spec (.of (Localization.Away ϖ))).residueField (t.hom default)) t.residueField :=
    GeometricPoint.residueFieldAlgebra t
  let pth : finiteEtaleFiberFunctor (t.map (B.inclusion.map g)) ≅ finiteEtaleFiberFunctor x :=
    eqToIso (congrArg (fun f => finiteEtaleFiberFunctor (⟨Ω, f⟩ : GeometricPoint V.obj)) hxg)
  let H' : ∀ n : ℕ, _ := fun n => padicLevelDirectImageStalkHom B W.obj W.property s B V x jW
    (Localization.Away ϖ) e hKc g hg t ρ₀ hρ₀ pth n
  let ε : ∀ n : ℕ, stalk.obj (D.obj (LAdicSheaf.padicLevel B V ℓ ℱ n)) →+
      (Fin r → ZMod (ℓ ^ (n + 1))) := fun n =>
    (AddEquiv.ulift (α := Fin r → ZMod (ℓ ^ (n + 1)))).toAddMonoidHom.comp
      (ConcreteCategory.hom (H' n))
  have hε : ∀ n (z : stalk.obj (D.obj (LAdicSheaf.padicLevel B V ℓ ℱ n))),
      ε n z = (ConcreteCategory.hom (H' n) z).down := fun _ _ => rfl
  have hεinj : ∀ n, Function.Injective (ε n) := fun n => AddEquiv.ulift.injective.comp
    (padicLevelDirectImageStalkHom_injective B W.obj W.property s B V x jW
        (Localization.Away ϖ) e hKc g
      hg t ρ₀ hρ₀ pth n)
  refine ⟨ε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hεinj
  · intro n c w
    have htors : (ℓ ^ (n + 1)) • w = 0 := hεinj n (by
      rw [map_nsmul, map_zero]
      funext i
      simp)
    change ε n (c • w) = PadicInt.toZModPow (n + 1) c • ε n w
    rw [smul_eq_toZModPow_val_nsmul n w htors, map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n + 1))), ZMod.natCast_zmod_val]
  · intro n w
    have h := padicLevelDirectImageStalkHom_sheafFiber_padicTransition B W.obj W.property s B V x jW
      (Localization.Away ϖ) e hKc g hg t ρ₀ hρ₀ pth n w
    have t1 : stalk.map (D.map (LAdicSheaf.padicTransition B V ℓ ℱ n)) =
        ((pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} ℤ_[ℓ])).map
          ((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jW).map
            (padicLevelMathlibTransition B V x ρ₀ hρ₀ n)) := rfl
    rw [t1, hε, hε]
    funext i
    have hi := congrFun h i
    rw [levelReduction_apply] at hi
    change (ConcreteCategory.hom (padicLevelDirectImageStalkHom B W.obj W.property s B V x jW
      (Localization.Away ϖ) e hKc g hg t ρ₀ hρ₀ pth n) _).down i =
      (levelRingHom
          (n + 1)) ((ConcreteCategory.hom (padicLevelDirectImageStalkHom B W.obj W.property s B V x
        jW (Localization.Away ϖ) e hKc g hg t ρ₀ hρ₀ pth (n + 1)) w).down i)
    convert hi using 4
  · intro M hM n w
    have h := padicLevelDirectImageStalkHom_sheafFiber_padicLevelMap B W.obj W.property s B V x jW
      (Localization.Away ϖ) e hKc g hg t ρ₀ hρ₀ pth M hM n w
    have t1 : stalk.map (D.map (LAdicSheaf.padicLevelMap (representationLAdicSheafMap B V x
        (canonicalFiniteLocallyConstantAbelianSheafEquivalence B V x) hρ₀ hρ₀ M hM) n)) =
        ((pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{u + 1} ℤ_[ℓ])).map
          ((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jW).map
            (padicLevelMathlibMap B V x ρ₀ hρ₀ M hM n)) := rfl
    rw [t1, hε, hε]
    convert h using 3
  · intro n w
    let a : GeometricPoint.Hom s s := Stacks.Frobenius.frobeniusPointHom W.obj y
    obtain ⟨ã, hã⟩ := exists_iso_comp_hom_eq_baseChangeStrictHenselizationEndomorphism B W.obj
      W.property s B V jW (Localization.Away ϖ) e t ht a
    have hãg := comp_inclusion_map_of_comp_baseChangeStrictHenselizationEndomorphism B W.obj
      W.property s B V jW (Localization.Away ϖ) e hKc g hg t a ã.hom hã
    have hF := padicLevelDirectImageStalkHom_sheafFiber_pointSmallEtaleHom B W.obj W.property s B
      V x jW (Localization.Away ϖ) e hKc g hg t ρ₀ hρ₀ pth a ã.hom hã hãg
      (GeometricPoint.sourceAutElement (S := V.obj) (t.map (B.inclusion.map g)) ã hãg)
      (GeometricPoint.sourceAutElement_hom_eq_finiteEtaleFiberMap (S := V.obj)
        (t.map (B.inclusion.map g)) ã hãg _ rfl) n w
    have t1 : Stacks.Frobenius.frobeniusStalk (ModuleCat.{u + 1} ℤ_[ℓ]) W.obj y
        (D.obj (LAdicSheaf.padicLevel B V ℓ ℱ n)) =
        (pointSmallEtaleHom s.hom s.hom a.hom a.comm).sheafFiber.app
          ((etaleModuleDirectImage.{u, 0} ℤ_[ℓ] jW).obj (padicLevelMathlib B V x ρ₀ hρ₀ n)) := rfl
    rw [t1, hε, hε]
    let τ : Ω →+* Ω := (Spec.preimage ã.hom).hom
    let τi : Ω →+* Ω := (Spec.preimage ã.inv).hom
    have hτ : Spec.map (CommRingCat.ofHom τ) = ã.hom := Spec.map_preimage _
    have hτi : Spec.map (CommRingCat.ofHom τi) = ã.inv := Spec.map_preimage _
    have hτ1 : ∀ z, τi (τ z) = z := comp_apply_eq_of_specMap_comp_eq (CommRingCat.ofHom τ)
      (CommRingCat.ofHom τi) (𝟙 _) (𝟙 _) (by
        rw [hτ, hτi, ã.inv_hom_id, Spec.map_id, Category.id_comp])
    have hτ2 : ∀ z, τ (τi z) = z := comp_apply_eq_of_specMap_comp_eq (CommRingCat.ofHom τi)
      (CommRingCat.ofHom τ) (𝟙 _) (𝟙 _) (by
        rw [hτ, hτi, ã.hom_inv_id, Spec.map_id, Category.id_comp])
    let τe : Ω ≃+* Ω := RingEquiv.ofRingHom τ τi (RingHom.ext hτ2) (RingHom.ext hτ1)
    obtain ⟨c, hc1, hc2⟩ := exists_ringHom_specMap_eq_conj
      (pullback.snd jW (strictHenselizationToBase B W.obj W.property s)) e he
      (baseChangeStrictHenselizationEndomorphism B W.obj W.property s B V jW a)
      (etaleLocalRingEndomorphism B W.obj W.property a).hom (pullback.lift_snd _ _ _)
    have hτc : ∀ k, τ (ι' k) = ι' (c k) := comp_apply_eq_of_specMap_comp_eq (CommRingCat.ofHom ι')
      (CommRingCat.ofHom τ) (CommRingCat.ofHom c) (CommRingCat.ofHom ι') (by
        rw [hτ, hc1]
        exact hã)
    let θA : etaleLocalRing B W.obj W.property s →ₐ[A] etaleLocalRing B W.obj W.property s :=
      { (etaleLocalRingEndomorphism B W.obj W.property a).hom with
        commutes' := fun z => by
          change (etaleLocalRingEndomorphism B W.obj W.property a).hom
            (structureSheafStalkFromLocalRing B W.obj W.property s (eAc z)) =
            structureSheafStalkFromLocalRing B W.obj W.property s (eAc z)
          exact RingHom.congr_fun
            (etaleLocalRingEndomorphism_comp_structureSheafStalkFromLocalRing B W.obj W.property a)
            _ }
    have hθiso : IsIso (etaleLocalRingEndomorphism B W.obj W.property a) := by
      have := geometricPointStalkMap_isIso B W.obj W.property a RingCat.{u}
      exact NatIso.isIso_app_of_isIso _ _
    have : IsLocalHom θA := ⟨fun z hz => (isUnit_map_iff
      (asIso (etaleLocalRingEndomorphism B W.obj W.property a)).ringCatIsoToRingEquiv z).mp hz⟩
    have hcardA : Nat.card (ResidueField A) = Nat.card (W.obj.residueField y) :=
      Nat.card_congr (ResidueField.mapEquiv eA).toEquiv
    have hθres : ∀ h, residue _ (θA h) ^ Nat.card (ResidueField A) = residue _ h := fun h => by
      rw [hcardA]
      exact residue_etaleLocalRingEndomorphism_pow B W.obj W.property a _
        (frobeniusPointHom_preimage_pow W.obj y) h
    let := IsIntegralClosure.MulSemiringAction A (V.obj.residueField (genericPoint V.obj)) L
      (integralClosure A L)
    have hFrq : Fr • P = P := by
      have hle : Fr • P ≤ P := by
        rw [Ideal.pointwise_smul_def, Ideal.map_le_iff_le_comap]
        intro b hb
        have h := P.add_mem (hFr b) (P.pow_mem_of_mem hb _ (Nat.card_pos (α := ResidueField A)))
        rwa [sub_add_cancel] at h
      have : (Fr • P).IsMaximal := by
        rw [Ideal.pointwise_smul_eq_comap]
        exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
      exact this.eq_of_le Ideal.IsPrime.ne_top' hle
    have hFrΦ := IsIntegralClosure.galAction_algEquiv_comp_eq_of_residue_pow A
      (V.obj.residueField (genericPoint V.obj)) L P (etaleLocalRing B W.obj W.property
          s) hInd Φ θA Fr hFrq _
      hFr hθres
    have : IsAlgClosure (V.obj.residueField (genericPoint V.obj)) Ω :=
      ⟨inferInstance, inferInstance⟩
    have : Normal (V.obj.residueField (genericPoint V.obj)) Ω := IsAlgClosure.normal _ _
    let G : Ω ≃ₐ[V.obj.residueField (genericPoint V.obj)] Ω := AlgEquiv.liftNormal Fr⁻¹ Ω
    have hG : ∀ l : L, G (algebraMap L Ω l) = algebraMap L Ω (Fr⁻¹ l) :=
      AlgEquiv.liftNormal_commutes Fr⁻¹ Ω
    let β : Ω ≃+* Ω := τe.trans G.symm.toRingEquiv
    have hβι : ∀ k, β (ι' k) = ι' k := by
      have hext : (β.toRingHom).comp ι' = ι' := by
        refine IsLocalization.ringHom_ext (nonZeroDivisors (etaleLocalRing B W.obj W.property s))
          (RingHom.ext fun h => ?_)
        change G.symm (τ (ι' (algebraMap _ _ h))) = ι' (algebraMap _ _ h)
        rw [hτc, hc2]
        change G.symm (algebraMap L Ω (ι (algebraMap _ _ (θA h)))) =
          algebraMap L Ω (ι (algebraMap _ _ h))
        rw [hιH, hιH]
        have h1 : ((Φ (θA h) : IsIntegralClosure.localizedSubring P) : L) =
            Fr⁻¹ ((Φ h : IsIntegralClosure.localizedSubring P) : L) := by
          rw [← hFrΦ h]; exact (Fr.symm_apply_apply _).symm
        rw [h1, ← hG, AlgEquiv.symm_apply_apply]
      exact fun k => RingHom.congr_fun hext k
    let αG : t.source ≅ t.source :=
      Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso G.toRingEquiv).op
    let αβ : t.source ≅ t.source := Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso β).op
    have hdec : ã.hom = (αG ≪≫ αβ).hom := by
      rw [← hτ]
      change Spec.map (CommRingCat.ofHom τ) =
        Spec.map (CommRingCat.ofHom (G.toRingEquiv : Ω →+* Ω)) ≫
          Spec.map (CommRingCat.ofHom (β : Ω →+* Ω))
      rw [← Spec.map_comp]
      congr 1
      ext z
      change τ z = G (G.symm (τ z))
      rw [AlgEquiv.apply_symm_apply]
    have hβt : αβ.hom ≫ t.hom = t.hom := by
      change Spec.map (CommRingCat.ofHom (β : Ω →+* Ω)) ≫ Spec.map (CommRingCat.ofHom ι') =
        Spec.map (CommRingCat.ofHom ι')
      rw [← Spec.map_comp]
      congr 1
      ext k
      exact hβι k
    have hGx : αG.hom ≫ x.hom = x.hom := by
      change Spec.map (CommRingCat.ofHom (G.toRingEquiv : Ω →+* Ω)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (V.obj.residueField (genericPoint V.obj)) Ω)) ≫
          V.obj.fromSpecResidueField (genericPoint V.obj) = _
      rw [← Category.assoc, ← Spec.map_comp]
      congr 2
      ext z
      exact G.commutes z
    have hGt : αG.hom ≫ (t.map (B.inclusion.map g)).hom = (t.map (B.inclusion.map g)).hom := by
      change αG.hom ≫ t.hom ≫ B.inclusion.map g = t.hom ≫ B.inclusion.map g
      rw [hxg]
      exact hGx
    have hβtg : αβ.hom ≫ (t.map (B.inclusion.map g)).hom = (t.map (B.inclusion.map g)).hom := by
      change αβ.hom ≫ t.hom ≫ B.inclusion.map g = t.hom ≫ B.inclusion.map g
      rw [← Category.assoc, hβt]
    have hσdec : GeometricPoint.sourceAutElement (S := V.obj) (t.map (B.inclusion.map g)) ã hãg =
        GeometricPoint.sourceAutElement (S := V.obj) (t.map (B.inclusion.map g)) αG hGt *
          GeometricPoint.sourceAutElement (S := V.obj) (t.map (B.inclusion.map g)) αβ hβtg := by
      rw [← GeometricPoint.sourceAutElement_trans]
      exact GeometricPoint.sourceAutElement_congr (S := V.obj) _ hdec _
    have hres : G.restrictNormal L = Fr⁻¹ := AlgEquiv.ext fun l =>
      (algebraMap L Ω).injective ((G.restrictNormal_commutes L l).trans (hG l))
    have hGφ : etaleFundamentalGroupMulEquiv pth
        (GeometricPoint.sourceAutElement (S := V.obj) (t.map (B.inclusion.map g)) αG hGt) =
        galoisToFundamentalGroup V.obj L Ω Fr⁻¹ := by
      rw [← hres, galoisToFundamentalGroup_restrictNormal_eq_sourceAutElement V.obj L Ω G hGx]
      exact (etaleFundamentalGroupMulEquiv_eqToIso_sourceAutElement (S := V.obj) hxg αG hGt).trans
        rfl
    have hβfix : levelRepresentation ρ₀ (n + 1) (etaleFundamentalGroupMulEquiv pth
        (GeometricPoint.sourceAutElement (S := V.obj) (t.map (B.inclusion.map g)) αβ hβtg))
        (ConcreteCategory.hom (H' n) w).down = (ConcreteCategory.hom (H' n) w).down := by
      obtain ⟨τ0, hτ0⟩ := GeometricPoint.exists_algEquiv_of_specMap_comp_hom t β hβt
      have : IsAlgClosure ((Spec (.of (Localization.Away ϖ))).residueField (t.hom default))
          t.residueField := ht
      have : Normal ((Spec (.of (Localization.Away ϖ))).residueField (t.hom default))
          t.residueField := IsAlgClosure.normal _ _
      have hmem := (mem_range_padicLevelDirectImageStalkHom_iff B W.obj W.property s B V x jW
        (Localization.Away ϖ) e hKc g hg t ρ₀ hρ₀ pth ht n
        (ULift.up (ConcreteCategory.hom (H' n) w).down)).mp ⟨w, rfl⟩
      have hαβ : αβ.hom = Spec.map (CommRingCat.ofHom τ0.toRingHom) := by
        change Spec.map (CommRingCat.ofHom (β : Ω →+* Ω)) = _
        rw [← hτ0]
        rfl
      exact hmem (τ0.restrictNormal _) τ0
        (fun z => AlgEquiv.restrictNormal_commutes τ0 _ z) αβ hαβ hβt
    have hlev : levelRepresentation ρ₀ (n + 1) (etaleFundamentalGroupMulEquiv pth
        (GeometricPoint.sourceAutElement (S := V.obj) (t.map (B.inclusion.map g)) ã hãg))
        (ConcreteCategory.hom (H' n) w).down =
        levelRepresentation ρ₀ (n + 1) (galoisToFundamentalGroup V.obj L Ω Fr⁻¹)
          (ConcreteCategory.hom (H' n) w).down := by
      rw [hσdec, map_mul, map_mul, mul_apply_eq_comp, hβfix, hGφ]
    convert hF.trans (hlev.trans (levelRepresentation_apply ρ₀ (n + 1) _ _)) using 3
  · intro v hv n
    obtain ⟨z, hz⟩ := (mem_range_padicLevelDirectImageStalkHom_iff B W.obj W.property s B V x jW
      (Localization.Away ϖ) e hKc g hg t ρ₀ hρ₀ pth ht n
      (ULift.up fun i => PadicInt.toZModPow (n + 1) (v i))).mpr (by
        intro σ0 τ0 hτ0 α hα hαt
        have hτι : ∀ k, τ0 (ι' k) = ι' k := by
          have h1 : Spec.map (CommRingCat.ofHom τ0.toRingHom) ≫ t.hom = t.hom := by
            rwa [← hα]
          exact comp_apply_eq_of_specMap_comp_eq (CommRingCat.ofHom ι')
            (CommRingCat.ofHom τ0.toRingHom) (CommRingCat.ofHom ι') (𝟙 _)
            (by rw [Spec.map_id, Category.id_comp]; exact h1)
        let τK : Ω ≃ₐ[V.obj.residueField (genericPoint V.obj)] Ω :=
          AlgEquiv.ofCommutes τ0.toRingEquiv (fun c => by
              change τ0 (algebraMap _ Ω c) = algebraMap _ Ω c
              rw [← RingHom.congr_fun hγ c, RingHom.comp_apply, hτι])
        have hspec : (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso τK.toRingEquiv).op).hom =
            α.hom := by rw [hα]; rfl
        have hαx : (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso τK.toRingEquiv).op).hom ≫
            x.hom = x.hom := by
          rw [hspec, ← hxg, ← Category.assoc, hαt]
        have hσ : etaleFundamentalGroupMulEquiv pth
            (GeometricPoint.sourceAutElement (S := V.obj) (t.map (B.inclusion.map g)) α (by
              change α.hom ≫ t.hom ≫ _ = t.hom ≫ _
              rw [← Category.assoc, hαt])) =
            galoisToFundamentalGroup V.obj L Ω (τK.restrictNormal L) := by
          rw [galoisToFundamentalGroup_restrictNormal_eq_sourceAutElement V.obj L Ω τK hαx]
          refine (etaleFundamentalGroupMulEquiv_eqToIso_sourceAutElement (S := V.obj) hxg α
            _).trans ?_
          exact GeometricPoint.sourceAutElement_congr (S := V.obj) x hspec.symm _
        let := IsIntegralClosure.MulSemiringAction A (V.obj.residueField (genericPoint V.obj)) L
          (integralClosure A L)
        have hI : τK.restrictNormal L ∈
            P.inertia Gal(L / V.obj.residueField (genericPoint V.obj)) := by
          rw [← IsIntegralClosure.fixingSubgroup_inertiaFixedField A
            (V.obj.residueField (genericPoint V.obj)) L P]
          intro ⟨z, hz⟩
          change (τK.restrictNormal L) z = z
          rw [← hιrange] at hz
          obtain ⟨k, rfl⟩ := hz
          exact (algebraMap L Ω).injective ((τK.restrictNormal_commutes L _).trans (hτι k))
        have hvσ := hv _ (Subgroup.mem_map_of_mem _ hI)
        rw [hσ]
        change levelRepresentation ρ₀ (n + 1) _ (fun i => PadicInt.toZModPow (n + 1) (v i)) = _
        rw [levelRepresentation_map_toZModPow]
        change (fun i => PadicInt.toZModPow (n + 1) (((ρ₀
          ((galoisToFundamentalGroup V.obj L Ω).toMonoidHom
            (τK.restrictNormal L))).val *ᵥ v) i)) = _
        rw [hvσ])
    exact ⟨z, (hε n z).trans (congrArg ULift.down hz)⟩

end Stacks.EtaleCohomology

end
