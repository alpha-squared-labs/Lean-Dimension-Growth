/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryLocalSystem
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictSliceSections
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleConstantSectionsPullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafPushforwardNormal

/-! On a normal integral scheme a binary module sheaf with one-dimensional
geometric stalks is constant on a nonempty open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleField EtaleCech EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

local notation "F₂" => ZMod 2
local notation "B" => ModuleCat.{0} F₂
local notation "N" => ModuleCat.of F₂ F₂
local notation:max "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) B).obj (N)
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]

private theorem sectionGerm_zero_iff_mem (p : Spec (.of Ω) ⟶ S) (F : Sheaf S.smallEtaleTopology B)
    (U : S.Etale) (v : (Scheme.pointSmallEtale p).fiber.obj U) (a : F.obj.obj (op U)) :
    (Scheme.pointSmallEtale p).toPresheafFiber U v F.obj a = 0 ↔ v.left (default : Spec (.of Ω)) ∈ sectionVanishingOpen F U a := by
  let Φ := Scheme.pointSmallEtale p
  constructor
  · intro h
    obtain ⟨W,j,w,eq,zero⟩ := (Φ.toPresheafFiber_eq_iff' U v a 0).mp (h.trans (map_zero _).symm)
    exact ⟨W,j,⟨w.left (default : Spec (.of Ω)),congrArg (fun t : Φ.fiber.obj U ↦ t.left (default : Spec (.of Ω))) eq⟩,by simpa only [map_zero] using zero⟩
  · rintro ⟨W,j,⟨y,hy⟩,zero⟩
    obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed j.left v.left y hy
    let w : Φ.fiber.obj W := Over.homMk l (by
      change l ≫ W.hom = p
      rw [← MorphismProperty.Over.w j,← Category.assoc,hl]
      exact Over.w v)
    have eq : Φ.fiber.map j w = v := Over.OverMorphism.ext hl
    rw [← eq,← Φ.toPresheafFiber_w_apply,zero,map_zero]

private def binaryLineOfSection (F : Sheaf S.smallEtaleTopology B)
    (rank : ∀ x : S, Nonempty ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F ≅ N))
    (a : F.obj.obj (op (baseObject S))) (live : ∀ x : S, x ∉ sectionVanishingOpen F (baseObject S) a) :
    F ≅ L S := by
  let h : L S ⟶ F := (sectionsConstantHom (R := F₂) S).hom.app F (ULift.up a)
  have eval : ((toSheafify S.smallEtaleTopology ((Functor.const _).obj (N))).app (op (baseObject S)) ≫
      h.hom.app (op (baseObject S))) (1 : F₂) = a :=
    (sectionsConstantHom_inv_apply F h).symm.trans
      (congrArg ULift.down (((sectionsConstantHom (R := F₂) S).app F).addCommGroupIsoToAddEquiv.symm_apply_apply (ULift.up a)))
  have : IsIso h := by
    apply (EtaleLinearHom.geometricStalks_conservative.isIso_iff h).mpr
    intro x
    let p := geometricPoint x
    let Φ := Scheme.pointSmallEtale p
    let b : Φ.fiber.obj (baseObject S) := Over.homMk p (Category.comp_id _)
    let z := Φ.sheafFiber.map h
    have nonzero : z ≠ 0 := by
      intro eq
      have v := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality h.hom (baseObject S) b)
        ((toSheafify S.smallEtaleTopology ((Functor.const _).obj (N))).app (op (baseObject S)) (1 : F₂))
      have he : Φ.toPresheafFiber (baseObject S) b F.obj a = 0 := by
        rw [← eval]
        exact v.symm.trans (by change z _ = 0; rw [eq]; rfl)
      exact live x (by simpa [b,p] using (sectionGerm_zero_iff_mem p F _ b a).mp he)
    let left := Φ.sheafFiberConstantSheafIso (N)
    have : IsSimpleModule F₂ ((Φ.sheafFiber (A := B)).obj (L S)) := IsSimpleModule.congr left.toLinearEquiv
    have inj : Function.Injective z := z.hom.injective_of_ne_zero (fun eq ↦ nonzero (ModuleCat.hom_ext eq))
    have : Finite ((Φ.sheafFiber (A := B)).obj (L S)) := Finite.of_equiv F₂ left.symm.toLinearEquiv.toEquiv
    exact (ConcreteCategory.isIso_iff_bijective z).mpr ⟨inj,
      (Finite.injective_iff_surjective_of_equiv (left ≪≫ (rank x).some.symm).toLinearEquiv.toEquiv).mp inj⟩
  exact (asIso h).symm

/-- A nowhere-vanishing section on an étale chart trivializes a binary sheaf
on the open image of the chart, whenever the geometric stalks have rank one. -/
private def binaryLineOnImage (F : Sheaf S.smallEtaleTopology B)
    {Z : Scheme.{0}} (f : Z ⟶ S) [Etale f] (orientation : (arithmeticPullback f B).obj F ≅ L Z) :
    let O : S.Opens := ⟨Set.range f, f.isOpenMap.isOpen_range⟩
    (arithmeticPullback O.ι B).obj F ≅ L O.toScheme := by
  let O : S.Opens := ⟨Set.range f, f.isOpenMap.isOpen_range⟩
  let j := IsOpenImmersion.lift O.ι f O.range_ι.ge
  have fac : j ≫ O.ι = f := IsOpenImmersion.lift_fac ..
  have : Etale (j ≫ O.ι) := fac.symm ▸ ‹Etale f›
  have : Etale j := Etale.of_comp j O.ι
  let U := Scheme.Etale.mk j
  let G := (arithmeticPullback O.ι B).obj F
  let t : (arithmeticPullback j B).obj G ≅ L Z := ((arithmeticPullbackComp B j O.ι).app F).symm ≪≫
    eqToIso (congrArg (fun m ↦ (arithmeticPullback m B).obj F) fac) ≪≫ orientation
  apply fourierBinaryLocallyConstantIso
  let terminal : IsTerminal (baseObject O.toScheme) := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ g ↦ eq_toBase g)
  apply (G.isLocallyConstantIn_iff_of_isTerminal _ terminal).mpr
  apply (covering_iff _).mpr
  intro x
  obtain ⟨z,hz⟩ := x.property
  refine ⟨U,toBase U,z,(locallyConstantSieve_arithmetic B G _ _).mpr ⟨N,⟨Iso.refl _⟩,⟨t⟩⟩,?_⟩
  apply O.ι.isOpenEmbedding.injective
  exact (congrArg (fun m : Z ⟶ S ↦ m z) fac).trans hz

/-- On a normal integral base, a binary module sheaf with a one-dimensional
stalk at every geometric point is constant on a nonempty Zariski open.
The sheaf need not be known constructible or locally constant. -/
theorem fourierGenericBinaryLineOfStalks [IsIntegral S] [IsNormal S] (F : Sheaf S.smallEtaleTopology B)
    (rank : ∀ {E : Type} [Field E] [IsSepClosed E] (p : Spec (.of E) ⟶ S),
      Nonempty ((Scheme.pointSmallEtale p).sheafFiber.obj F ≅ N)) :
    ∃ O : S.Opens, (O : Set S).Nonempty ∧ Nonempty ((arithmeticPullback O.ι B).obj F ≅ L O.toScheme) := by
  let p := geometricPoint (genericPoint S)
  let Φ := Scheme.pointSmallEtale p
  let ξ : Spec (.of (SeparableClosure (S.residueField (genericPoint S)))) := default
  let e := (rank p).some
  obtain ⟨U,v,a,eq⟩ := Φ.toPresheafFiber_jointly_surjective (P := F.obj) (e.inv 1)
  have nz : Φ.toPresheafFiber U v F.obj a ≠ 0 := by
    rw [eq]
    exact e.symm.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero
  have outside := mt (sectionGerm_zero_iff_mem p F U v a).mpr nz
  obtain ⟨Z,g,openg,intZ,z,hz⟩ := Stacks.EtaleCohomology.exists_isIntegral_open_of_etale (X := S) U.hom (v.left ξ)
  let f : Z ⟶ S := g ≫ U.hom
  have : Etale f := inferInstanceAs (Etale (g ≫ U.hom))
  have hη : f (genericPoint Z) = genericPoint S := by
    have h := genericPoints_image_of_generalizingMap f.base (Flat.generalizingMap f)
      (show genericPoint Z ∈ genericPoints Z by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    change f (genericPoint Z) ∈ genericPoints S at h
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h
  have hzη : f z = genericPoint S := by
    change U.hom (g z) = _
    rw [hz]
    exact (congrArg (fun m ↦ (m : Spec (.of (SeparableClosure (S.residueField (genericPoint S)))) ⟶ S) ξ)
      (Over.w v)).trans (geometricPoint_image _)
  have : LocallyQuasiFinite f := (locallyQuasiFinite_of_etale f).2
  have : DiscreteTopology ↥(f.base ⁻¹' {genericPoint S}) :=
    isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton _)
  have sp : (⟨genericPoint Z,hη⟩ : ↥(f.base ⁻¹' {genericPoint S})) ⤳ ⟨z,hzη⟩ :=
    Topology.IsEmbedding.subtypeVal.toIsInducing.specializes_iff.mp (genericPoint_specializes _)
  have geq : genericPoint Z = z := congrArg Subtype.val sp.eq
  have off (t : Z) : g t ∉ sectionVanishingOpen F U a := by
    intro mem
    have h := (genericPoint_specializes t).mem_open (g ⁻¹ᵁ sectionVanishingOpen F U a).isOpen mem
    change g (genericPoint Z) ∈ sectionVanishingOpen F U a at h
    rw [geq,hz] at h
    exact outside h
  let T := Scheme.Etale.mk f
  let G := (chartRestriction F₂ T).obj F
  let d : (stageSite T).obj (baseObject T.left) ⟶ U := MorphismProperty.Over.homMk g (by
    change g ≫ U.hom = 𝟙 Z ≫ f
    rw [Category.id_comp])
  let b : G.obj.obj (op (baseObject Z)) := F.obj.map d.op a
  have live (t : Z) : t ∉ sectionVanishingOpen G (baseObject Z) b := by
    change t ∉ sectionVanishingOpen ((chartRestriction F₂ T).obj F) (baseObject T.left) _
    rw [stageSectionVanishingOpen]
    rintro ⟨V,h,⟨y,hy⟩,zero⟩
    apply off t
    refine ⟨V,h ≫ d,⟨y,congrArg g hy⟩,?_⟩
    simpa only [op_comp,Functor.map_comp_apply] using zero
  let cmp := (chartRestrictionIso F₂ T).app F
  have stalk (x : Z) : Nonempty ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G ≅ N) := by
    let q := geometricPoint x
    exact ⟨(Scheme.pointSmallEtale q).sheafFiber.mapIso cmp.symm ≪≫ (arithmeticPullbackStalk f B q).app F ≪≫
      (rank (q ≫ f)).some⟩
  exact ⟨⟨Set.range f, f.isOpenMap.isOpen_range⟩,Set.range_nonempty f,
    ⟨binaryLineOnImage F f (cmp ≪≫ binaryLineOfSection G stalk b live)⟩⟩

end DimensionGrowth
