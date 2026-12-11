/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveInteriorExcision
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryCoordinates
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactDegreeOneLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDegreeZero

/-! The boundary contribution to the weak local weight estimate on a curve
in Weil II, 1.8.1. Ordinary direct image on the interior allows ramification
at the points missing from the lisse locus. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U W X : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

private theorem directImage_section_zero (j : U ⟶ W) [PreirreducibleSpace U]
    (F : Sheaf U.smallEtaleTopology M) {P : ObjectProperty M}
    (lisse : F.IsLocallyConstantIn _ P) (V : W.Etale)
    (meet : Nonempty ((etaleBaseChange j).obj V).left)
    (s : ((push j R).obj F).obj.obj (op (baseObject W)))
    (zero : ((push j R).obj F).obj.map (toBase V).op s = 0) : s = 0 := by
  let B := etaleBaseChange j
  let e : B.obj (baseObject W) ≅ baseObject U :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 W) j)) (Category.comp_id _)
  let t := F.obj.map e.inv.op s
  have h : F.obj.map (toBase (B.obj V)).op t = 0 := by
    change F.obj.map _ (F.obj.map _ s) = 0
    rw [← Functor.map_comp_apply, ← op_comp]
    have eq : toBase (B.obj V) ≫ e.inv = B.map (toBase V) := by
      apply (cancel_mono e.hom).mp
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
      exact (eq_toBase _).symm
    rw [eq]
    exact zero
  have ht := restrict_eq_zero_of_neighbourhood F (baseObject U)
    ((F.isLocallyConstantIn_iff P).mp lisse _) t h
  rw [← eq_toBase (𝟙 (baseObject U)), op_id, F.obj.map_id] at ht
  exact (ModuleCat.mono_iff_injective (F.obj.map e.inv.op)).mp inferInstance
    (ht.trans (map_zero _).symm)

/-- Compact sections of j_*F vanish when the closure of the preirreducible
lisse locus meets the outer boundary. Only the restriction to U is lisse. -/
theorem compactOpenDirectImage_sections_zero (j : U ⟶ W) (k : W ⟶ X) [IsOpenImmersion k]
    [PreirreducibleSpace U] (F : Sheaf U.smallEtaleTopology M) {P : ObjectProperty M}
    (lisse : F.IsLocallyConstantIn _ P)
    (boundary : ∃ x ∈ closure (Set.range (j ≫ k)), x ∉ Set.range k) :
    IsZero (((extensionByZero k R).obj ((push j R).obj F)).obj.obj (op (baseObject X))) := by
  let H := (push j R).obj F
  let G := (extensionByZero k R).obj H
  let e := restrictionIso k H
  let O := (openSite k).obj (baseObject W)
  have ho : O.hom = k := Category.id_comp k
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro s
  apply eq_zero_of_restrict_of_boundary G O s _ (fun y hy ↦ extensionByZero_boundary k H y (ho ▸ hy))
  obtain ⟨x,hx,out⟩ := boundary
  obtain ⟨V,v,hv,van⟩ := exists_zero_neighbourhood G (geometricPoint x)
    (extensionByZero_boundary k H x out) s
  have xv : x ∈ Set.range V.hom := ⟨v,hv.trans (geometricPoint_image x)⟩
  obtain ⟨_,hm,u,rfl⟩ := mem_closure_iff.mp hx (Set.range V.hom) V.hom.isOpenMap.isOpen_range xv
  let A : W.Etale := Scheme.Etale.mk (pullback.snd V.hom k)
  let b : (openSite k).obj A ⟶ V :=
    MorphismProperty.Over.homMk (pullback.fst V.hom k) pullback.condition
  have meet : Nonempty ((etaleBaseChange j).obj A).left := by
    have ha : j u ∈ Set.range A.hom := by
      change j u ∈ Set.range (pullback.snd V.hom k)
      rwa [Scheme.Pullback.range_snd]
    have hu : u ∈ Set.range (pullback.snd A.hom j) := by
      rwa [Scheme.Pullback.range_snd]
    exact ⟨hu.choose⟩
  let t := G.obj.map (toBase O).op s
  let a := e.inv.hom.app (op (baseObject W))
  have ha : H.obj.map (toBase A).op (a t) = 0 := by
    rw [← e.inv.hom.naturality_apply]
    change e.inv.hom.app (op A) (G.obj.map ((openSite k).map (toBase A)).op (G.obj.map (toBase O).op s)) = 0
    rw [restrict_global, ← restrict_global G b, van, (G.obj.map b.op).hom.map_zero]
    exact (e.inv.hom.app (op A)).hom.map_zero
  have hz := directImage_section_zero j F lisse A meet (a t) ha
  exact (ModuleCat.mono_iff_injective a).mp inferInstance (hz.trans (map_zero _).symm)

/-- In every compactification of a nonproper scheme W, a locally constant
sheaf on a dense preirreducible open U has H⁰_c(W, j_*F) = 0. -/
theorem compactOpenDirectImage_zero {Y : Scheme.{0}} {f : W ⟶ Y}
    (c : TauCeti.Compactification f) (nonproper : ¬ IsProper f) (j : U ⟶ W)
    (dense : DenseRange j) [PreirreducibleSpace U] (F : Sheaf U.smallEtaleTopology M)
    {P : ObjectProperty M} (lisse : F.IsLocallyConstantIn _ P) :
    Subsingleton (compactCohomology c.j ((push j R).obj F) 0) := by
  apply degreeZero_of_globalSections_isZero
  apply compactOpenDirectImage_sections_zero j c.j F lisse
  obtain ⟨x, hx, out⟩ := exists_boundary_specialization c nonproper
  refine ⟨x, ?_, out⟩
  apply closure_minimal _ isClosed_closure hx
  rintro _ ⟨w, rfl⟩
  change c.j w ∈ closure (Set.range (c.j ∘ j))
  rw [Set.range_comp]
  exact image_closure_subset_closure_image c.j.continuous ⟨w, dense w, rfl⟩

variable (j : U ⟶ W) (k : W ⟶ X) [IsOpenImmersion j] [IsOpenImmersion k]
local notation:max "D" => forget₂ M AddCommGrpCat.{0}

/-- Restricting the ordinary direct image of an open immersion recovers
the coefficient sheaf, including at the level of its concrete sections. -/
def restrictOpenDirectImage (F : Sheaf U.smallEtaleTopology M) :
    (arithmeticPullback j M).obj ((push j R).obj F) ≅ F := by
  let a : openSite j ⊣ etaleBaseChange j := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ j inferInstance trivial
  let e : openSite j ⋙ etaleBaseChange j ≅ 𝟭 U.Etale := (asIso a.unit).symm
  exact (arithmeticPullbackOpenRestriction M j).app _ ≪≫
    (Functor.sheafPushforwardContinuousComp' e M _ _ _).app F ≪≫
    (Functor.sheafPushforwardContinuousId M _).app F

variable {I Ω : Type} [Field Ω] [IsSepClosed Ω] [Finite I]
  (p : I → (Spec (.of Ω) ⟶ W)) [∀ i, IsClosedImmersion (p i ≫ k)]
  (distinct : Function.Injective fun i ↦ p i default)
  (punctures : ∀ w : W, w ∉ Set.range j ↔ ∃ i, p i default = w)
  [PreirreducibleSpace U] (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} R)) {P : ObjectProperty (ModuleCat.{0} R)}
  (lisse : F.IsLocallyConstantIn U.smallEtaleTopology P)
  (boundary : ∃ x ∈ closure (Set.range (j ≫ k)), x ∉ Set.range k)

include distinct punctures lisse boundary in
/-- The boundary summands in Weil II §1.8 on a geometric curve.
The canonical connecting map injects the product of the puncture stalks of
j_*F into the first compact cohomology of U. The compactification can have
further boundary points, and the coefficients need only form a commutative ring. -/
def punctureStalksToCompactFirst :
    {m : ((i : I) → ((Scheme.pointSmallEtale (p i)).sheafFiber.obj ((push j R).obj F) : M)) →+
      compactCohomology (R := R) (j ≫ k) F 1 // Function.Injective m} := by
  let H := (push j R).obj F
  let G := (extensionByZero k R).obj H
  let S := openLocalization (j ≫ k) G
  let A := sheafCompose X.smallEtaleTopology (D)
  let Q := A.obj S.X₃
  let φ (i : I) := Scheme.pointSmallEtale (p i ≫ k)
  have lost (i : I) : (p i ≫ k) default ∉ Set.range (j ≫ k) := by
    rintro ⟨u,eq⟩
    exact (punctures _).mpr ⟨i,rfl⟩ ⟨u, k.isOpenEmbedding.injective eq⟩
  let stalk (i : I) : ((Scheme.pointSmallEtale (p i)).sheafFiber.obj H : M) ≃+ ((φ i).sheafFiber (A := AddCommGrpCat.{0})).obj Q := by
    let Ψ := Scheme.pointSmallEtale (p i)
    let v := Ψ.sheafFiber.mapIso ((restrictionIso k H) ≪≫ ((arithmeticPullbackOpenRestriction M k).app G).symm) ≪≫
      (arithmeticPullbackStalk k M (p i)).app G
    have iso := openLocalization_boundary_isIso (j ≫ k) (p i ≫ k) G (lost i)
    exact ((D).mapIso (v ≪≫ asIso ((φ i).sheafFiber.map S.g)) ≪≫
      ((φ i).sheafFiberCompIso (D)).symm.app S.X₃).addCommGroupIsoToAddEquiv
  have supp (x : X) (out : ∀ i, x ≠ (p i ≫ k) default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj Q) := by
    let Ψ := Scheme.pointSmallEtale (geometricPoint x)
    have z : IsZero (Ψ.sheafFiber.obj S.X₃) := by
      by_cases h : x ∈ Set.range (j ≫ k)
      · exact openLocalization_zero_on_open (j ≫ k) _ G (by simpa using h)
      · have := openLocalization_boundary_isIso (j ≫ k) (geometricPoint x) G (by simpa using h)
        apply IsZero.of_iso _ (asIso (Ψ.sheafFiber.map S.g)).symm
        apply extensionByZero_boundary k H
        rintro ⟨w,rfl⟩
        have hw : w ∉ Set.range j := fun ⟨u,hu⟩ ↦ h ⟨u,congrArg k hu⟩
        obtain ⟨i,hi⟩ := (punctures w).mp hw
        exact out i (congrArg k hi.symm)
    exact ((D).map_isZero z).of_iso ((Ψ.sheafFiberCompIso (D)).app S.X₃)
  let coord := finitePunctureGlobalGerms (fun i ↦ p i ≫ k) Q
    (fun _ _ h ↦ distinct (k.isOpenEmbedding.injective h)) supp
  let seq := EtaleLinearHom.shortExact_underlyingAbelian S (openLocalization_shortExact _ G)
  let δ := Sheaf.H.δ.{0} seq 0 1 rfl
  have inj : Function.Injective δ := by
    apply (injective_iff_map_eq_zero δ).mpr
    intro x hx
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₃.{0} seq x rfl hx
    have zero := degreeZero_of_globalSections_isZero G (compactOpenDirectImage_sections_zero j k F lisse boundary)
    rw [← hy, zero.elim y 0, map_zero]
  let C := extensionByZero (j ≫ k) R ⋙ A ⋙ Sheaf.functorH.{0} X.smallEtaleTopology 1
  let target := (C.mapIso (sharedOpen_restrictExtension j k H ≪≫ restrictOpenDirectImage j F)).addCommGroupIsoToAddEquiv
  let src := (AddEquiv.piCongrRight stalk).trans coord.symm
  exact ⟨target.toAddMonoidHom.comp (δ.comp src.toAddMonoidHom), target.injective.comp (inj.comp src.injective)⟩

section Relative
open DimensionGrowth.EndpointOrthogonality CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard

omit [PreirreducibleSpace U] in
/-- The degree-zero boundary map to the open degree-one direct image
is Galois equivariant at an arithmetic point. It is injective at that
point as soon as the compactified middle sheaf has zero degree-zero stalk. -/
theorem boundaryStalk_map_to_compactFirst {Y : Scheme.{0}} (f : X ⟶ Y) (u : U ⟶ X) [IsOpenImmersion u]
    {L Ω E : Type} [Field L] [Field Ω] [IsSepClosed Ω] [Algebra L Ω] [Field E]
    (c : Spec (.of L) ⟶ Y) (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} E))
    (zero : IsZero ((rationalGeometricPoint (Ω := Ω) c).sheafFiber.obj ((push f E).obj G))) :
    let P := rationalGeometricPoint (Ω := Ω) c
    let B := (push f E).obj (openLocalization u G).X₃
    let H := ((push f E).rightDerived 1).obj (openLocalization u G).X₁
    ∃ φ : (P.sheafFiber.obj B : ModuleCat E) →ₗ[E] (P.sheafFiber.obj H : ModuleCat E),
      Function.Injective φ ∧ ∀ σ : Gal(Ω/L), ∀ x,
        φ (rationalStalkAction c B σ x) = rationalStalkAction c H σ (φ x) := by
  let P := rationalGeometricPoint (Ω := Ω) c
  let S := openLocalization u G
  let imageFunctor := (push f E).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := imageFunctor.mapTriangle.obj (boundedLocalizationTriangle (openLocalization_shortExact u G))
  have ht := imageFunctor.map_distinguished _ (boundedLocalizationTriangle_distinguished (openLocalization_shortExact u G))
  let e (A : Sheaf X.smallEtaleTopology (ModuleCat.{0} E)) :=
    boundedRightDerivedIso (push f E) A 0 ≪≫ (push f E).rightDerivedZeroIsoSelf.app A
  let δ := DerivedCategory.HomologySequence.δ T 0 1 rfl
  have exactStalk := (DerivedCategory.HomologySequence.exact₃ T ht 0 1 rfl).map P.sheafFiber
  have z := zero.of_iso (P.sheafFiber.mapIso (e G))
  have mono : Mono (P.sheafFiber.map δ) := exactStalk.mono_g (z.eq_of_src _ _)
  let m := (e S.X₃).inv ≫ δ ≫ (boundedRightDerivedIso (push f E) S.X₁ 1).hom
  have mon : Mono (P.sheafFiber.map m) := by
    simp only [m, Functor.map_comp]
    infer_instance
  refine ⟨(P.sheafFiber.map m).hom, (ModuleCat.mono_iff_injective _).mp mon, fun σ x ↦ ?_⟩
  exact (ConcreteCategory.congr_hom ((rationalPointAutomorphism c σ).sheafFiber.naturality m) x).symm

end Relative
end DimensionGrowth.Deligne
