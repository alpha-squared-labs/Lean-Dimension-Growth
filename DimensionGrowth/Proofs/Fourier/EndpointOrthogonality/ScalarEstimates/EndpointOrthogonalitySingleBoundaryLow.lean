/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityTatePunctureCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationScalarSections

/-! Low compact cohomology for an open with a single rational geometric
boundary point. The boundary map is computed from the actual stalk of the
coefficient sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale p

private theorem bijective_agree {A B : Type} (e : A ≃ B) {g : A → B} (h : ∀ x, e x = g x) :
    Function.Bijective g := (funext h : (e : A → B) = g) ▸ e.bijective

theorem germBijective_of_iso {F G : Sheaf X.smallEtaleTopology Ab} (v : F ≅ G)
    (h : Function.Bijective (globalEtaleGerm p F)) : Function.Bijective (globalEtaleGerm p G) := by
  let a := ((Sheaf.functorH.{0} X.smallEtaleTopology 0).mapIso v).addCommGroupIsoToAddEquiv
  let b := ((Φ).sheafFiber.mapIso v).addCommGroupIsoToAddEquiv
  let t := AddEquiv.ofBijective (globalEtaleGerm p F) h
  apply bijective_agree ((a.symm.trans t).trans b).toEquiv
  intro x
  have e := (globalEtaleGerm_natural p v.hom (a.symm x)).symm
  change b (t (a.symm x)) = globalEtaleGerm p G x
  exact e.trans (congrArg (globalEtaleGerm p G) (a.apply_symm_apply x))

/-- On an irreducible scheme, evaluation at any geometric point is a bijection
on sections of any finite constant abelian coefficient group. -/
theorem finiteConstantGerm_bijective [IrreducibleSpace X] (A : Ab) [Finite A] :
    Function.Bijective (globalEtaleGerm p ((constantSheaf X.smallEtaleTopology Ab).obj A)) := by
  let V := baseObject X
  let J := X.smallEtaleTopology
  let M := ModuleCat.of ℤ A
  let F := (constantSheaf J Ab).obj A
  let N := (Functor.const X.Etaleᵒᵖ).obj A
  let c := ((Sheaf.H.equiv₀ F (sectionTerminal X)).symm.toAddMonoidHom).comp ((toSheafify J N).app (op V)).hom
  have : IrreducibleSpace V.left := inferInstanceAs (IrreducibleSpace X)
  have nonempty := (bot_not_cover_iff V).mpr (inferInstanceAs (Nonempty X))
  let m := (toSheafify J ((Functor.const X.Etaleᵒᵖ).obj M)).app (op V)
  let me := Equiv.ofBijective m ⟨Presheaf.injective_app_of_isLocallyInjective_const J _ nonempty,
    constantSection_surjective_of_irreducible M V⟩
  let E := ((sheafToPresheaf J Ab ⋙ (evaluation _ _).obj (op V)).mapIso
    (constantUnderlyingAbelian (X:=X) M)).addCommGroupIsoToAddEquiv
  let size : A ≃ Sheaf.H.{0} F 0 := (me.trans E.toEquiv).trans (Sheaf.H.equiv₀ F (sectionTerminal X)).symm.toEquiv
  have hc : Function.Bijective c := by
    have inj : Function.Injective c := (Sheaf.H.equiv₀ F (sectionTerminal X)).symm.injective.comp
      (Presheaf.injective_app_of_isLocallyInjective_const J _ nonempty)
    exact ⟨inj,(Finite.injective_iff_surjective_of_equiv size).mp inj⟩
  let e := (Φ).sheafFiberConstantSheafIso A
  let ce := AddEquiv.ofBijective c hc
  apply bijective_agree (ce.symm.trans e.symm.addCommGroupIsoToAddEquiv).toEquiv
  intro a
  obtain ⟨v,rfl⟩ := hc.surjective a
  change e.inv (ce.symm (ce v)) = globalEtaleGerm p F (c v)
  rw [ce.symm_apply_apply]
  apply e.addCommGroupIsoToAddEquiv.injective
  change e.hom (e.inv v) = e.hom (globalEtaleGerm p F (c v))
  rw [e.inv_hom_id_apply]
  let z : (Φ).fiber.obj V := Over.homMk p (Category.comp_id _)
  let d := Sheaf.H.equiv₀ F (sectionTerminal X)
  change v = e.hom ((Φ).toPresheafFiber V z F.obj (d (d.symm ((toSheafify J N).app (op V) v))))
  rw [d.apply_symm_apply]
  exact (ConcreteCategory.congr_hom ((Φ).toSheafify_toPresheafFiber_sheafFiberConstantSheafIso_hom A V z) v).symm

variable {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] [IsClosedImmersion p]
  (single : ∀ x : X, x ∉ Set.range j ↔ x = p default)
  (F : Sheaf X.smallEtaleTopology Ab)
local notation "ForgetAb" => sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} ℤ) Ab)
local notation "L" => openLocalization j (integralModel F)
local notation "S" => (L).map (ForgetAb)

include single in
/-- If evaluation at the omitted point identifies the global sections of the
ambient sheaf with its fibre, the boundary map in ordinary degree zero is bijective. -/
theorem singleBoundary_map_bijective (hg : Function.Bijective (globalEtaleGerm p F)) :
    Function.Bijective (Sheaf.H.map (S).g 0) := by
  let pts (_ : Unit) := p
  let Q := (S).X₃
  have support (x : X) (away : ∀ i : Unit, x ≠ pts i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj Q) := by
    let Ψ := Scheme.pointSmallEtale (geometricPoint x)
    have inside : geometricPoint x default ∈ Set.range j := by
      rw [geometricPoint_image]
      by_contra h
      exact away () ((single x).mp h)
    let z := openLocalization_zero_on_open j (geometricPoint x) (integralModel F) inside
    exact ((forget₂ (ModuleCat ℤ) Ab).map_isZero z).of_iso ((Ψ.sheafFiberCompIso _).app (L).X₃)
  let germQ := (finitePunctureGlobalGerms pts Q (fun _ _ _ ↦ Subsingleton.elim _ _) support).trans
    (AddEquiv.piUnique (fun i : Unit ↦ ↑((Scheme.pointSmallEtale (pts i)).sheafFiber.obj Q)))
  have atBoundary := openLocalization_boundary_isIso j p (integralModel F) ((single _).mpr rfl)
  let D := forget₂ (ModuleCat.{0} ℤ) Ab
  let e := (Φ).sheafFiberCompIso D
  have m : IsIso (((Φ).sheafFiber (A := ModuleCat ℤ) ⋙ D).map (L).g) :=
    inferInstanceAs (IsIso (D.map ((Φ).sheafFiber.map (L).g)))
  have : IsIso ((Φ).sheafFiber.map (S).g) := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk (L).g))).mpr m
  let π := (asIso ((Φ).sheafFiber.map (S).g)).addCommGroupIsoToAddEquiv
  let germF := AddEquiv.ofBijective (globalEtaleGerm p (S).X₂) (germBijective_of_iso p (integralModelIso F).symm hg)
  apply bijective_agree ((germF.trans π).trans germQ.symm).toEquiv
  intro a
  apply germQ.injective
  change germQ (germQ.symm _) = globalEtaleGerm p Q (Sheaf.H.map (S).g 0 a)
  rw [germQ.apply_symm_apply]
  exact (globalEtaleGerm_natural p (S).g a).symm

include single in
/-- With one such boundary point, compact degree zero vanishes; if the complete
first cohomology vanishes, compact degree one vanishes as well. -/
theorem singleBoundary_compactLow (hg : Function.Bijective (globalEtaleGerm p F))
    (h1 : Subsingleton (Sheaf.H.{0} F 1)) :
    Subsingleton (compactCohomology j (openIntegralModel j F) 0) ∧
      Subsingleton (compactCohomology j (openIntegralModel j F) 1) := by
  let short := EtaleLinearHom.shortExact_underlyingAbelian L (openLocalization_shortExact j (integralModel F))
  have g := singleBoundary_map_bijective p j single F hg
  have exact₂ := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' short 0)
  have exact₃ := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃' short 0 1 rfl)
  have : Mono (S).f := short.mono_f
  have zero : ∀ x : Sheaf.H.{0} (S).X₁ 0, Sheaf.H.map (S).f 0 x = 0 := fun x ↦
    g.injective (((exact₂ _).mpr ⟨x,rfl⟩).trans (map_zero _).symm)
  refine ⟨⟨fun x y ↦ Abelian.Ext.addEquiv₀.injective ((cancel_mono (S).f).mp ?_)⟩,?_⟩
  · exact (Sheaf.H.addEquiv₀_map (S).f x).symm.trans
      ((congrArg Abelian.Ext.addEquiv₀ ((zero x).trans (zero y).symm)).trans (Sheaf.H.addEquiv₀_map (S).f y))
  · have hM := ((Sheaf.functorH.{0} X.smallEtaleTopology 1).mapIso (integralModelIso F)).addCommGroupIsoToAddEquiv
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ short x (hM.injective (h1.elim _ _)) (n₀:=0) rfl
    exact hb.symm.trans ((exact₃ b).mpr (g.surjective b))

end DimensionGrowth.EndpointOrthogonality
