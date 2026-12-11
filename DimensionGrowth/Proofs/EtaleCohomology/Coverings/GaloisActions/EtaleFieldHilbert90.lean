/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisCover
public import DimensionGrowth.Proofs.Algebra.FieldExtensions.FieldUnitCocycleLift
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveKummer
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! Hilbert 90 for the actual unit sheaf on the full small étale site of a
field. A section of any sheaf quotient with kernel G_m lifts on a finite
Galois cover. Hilbert 90 corrects the lift and sheaf descent makes it global. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "B" => baseObject S
local notation "J" => (S).smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
local notation "Gm" => etaleUnits S
variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "T" => galoisObject K L
local notation "deckMap" g:arg => deck K L g

theorem deck_mul (g h : L ≃ₐ[K] L) : deckMap (g*h) = deckMap g ≫ deckMap h := by
  apply (Scheme.Etale.forget S ⋙ Over.forget S).map_injective
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

def unitsOnCover : (Gm).obj.obj (op T) ≃+ Additive Lˣ :=
  Scheme.gmObjSpecEquiv S (.of L) (T).hom

theorem unitsOnCover_action (g : L ≃ₐ[K] L) (u : Lˣ) :
    (Gm).obj.map (deckMap g).op ((unitsOnCover K L).symm (.ofMul u)) =
      (unitsOnCover K L).symm (.ofMul (g • u)) := by
  apply Additive.toMul.injective
  apply Units.ext
  change (Spec.map (CommRingCat.ofHom g.toRingHom)).appTop
    (Additive.toMul (α := Γ(Spec (.of L),⊤)ˣ) ((Scheme.gmObjSpecEquiv S (.of L) (T).hom).symm (.ofMul u)) : Γ(Spec (.of L),⊤)) =
    (Additive.toMul (α := Γ(Spec (.of L),⊤)ˣ) ((Scheme.gmObjSpecEquiv S (.of L) (T).hom).symm (.ofMul (g • u))) : Γ(Spec (.of L),⊤))
  rw [Scheme.coe_gmObjSpecEquiv_symm_apply, Scheme.coe_gmObjSpecEquiv_symm_apply]
  exact (congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom)) (u:L))).symm

theorem section_fixed (F : Sheaf (J) Ab) (z : F.obj.obj (op B)) (g : L ≃ₐ[K] L) :
    F.obj.map (deckMap g).op (F.obj.map (toBase T).op z) = F.obj.map (toBase T).op z := by
  rw [← Functor.map_comp_apply, ← op_comp, eq_toBase (deckMap g ≫ toBase T)]

variable {E Q : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{0}}

theorem liftOnGalois (π : E ⟶ Q) [Epi π] (z : Q.obj.obj (op B)) :
    ∃ (L : FiniteGaloisIntermediateField K (SeparableClosure K))
      (a : E.obj.obj (op (galoisObject K L))), π.hom.app _ a = Q.obj.map (toBase _).op z := by
  have : Sheaf.IsLocallySurjective π := (Sheaf.isLocallySurjective_iff_epi' (φ := π)).mpr inferInstance
  obtain ⟨U,f,x,hf,_⟩ := (covering_iff _).mp (Presheaf.imageSieve_mem J π.hom z) (default : S)
  obtain ⟨a,ha⟩ := hf
  obtain ⟨L,⟨g⟩⟩ := exists_galois_neighbourhood K U x
  refine ⟨L,E.obj.map g.op a,?_⟩
  rw [π.hom.naturality_apply, ha, ← Functor.map_comp_apply, ← op_comp, eq_toBase (g ≫ f)]

variable (i : etaleUnits (Spec (.of K)) ⟶ E) (π : E ⟶ Q) (w : i ≫ π = 0)
  (ex : (ShortComplex.mk i π w).ShortExact)

include ex in
private theorem correctLift (z : Q.obj.obj (op B)) (x : E.obj.obj (op T))
    (hx : π.hom.app _ x = Q.obj.map (toBase _).op z) :
    ∃ y : E.obj.obj (op T), π.hom.app _ y = π.hom.app _ x ∧ ∀ g, E.obj.map (deckMap g).op y = y := by
  let ev := sheafToPresheaf J Ab ⋙ (evaluation (S).Etaleᵒᵖ Ab).obj (op T)
  have : Mono i := ex.mono_f
  have inj := (AddCommGrpCat.mono_iff_injective (ev.map i)).mp (ev.map_mono i)
  have exactAt := (ShortComplex.ab_exact_iff_function_exact _).mp
    (ex.exact.map_of_mono_of_preservesKernel ev inferInstance inferInstance)
  let inc := (i.hom.app (op T)).hom.comp (unitsOnCover K L).symm.toAddMonoidHom
  let act (g : L ≃ₐ[K] L) := (E.obj.map (deckMap g).op).hom
  have comp (g h : L ≃ₐ[K] L) (v : E.obj.obj (op T)) : act (g*h) v = act g (act h v) := by
    change E.obj.map (deckMap (g*h)).op v = _
    rw [deck_mul, op_comp, Functor.map_comp_apply]
  have nat (g : L ≃ₐ[K] L) (u : Lˣ) : act g (inc (.ofMul u)) = inc (.ofMul (g • u)) := by
    exact (i.hom.naturality_apply (deckMap g).op _).symm.trans
      (congrArg (i.hom.app (op T)) (unitsOnCover_action K L g u))
  have stable (g : L ≃ₐ[K] L) : ∃ u, inc u = act g x - x := by
    have hz : π.hom.app (op T) (act g x - x) = 0 := by
      change (π.hom.app (op T)).hom (_ - _) = 0
      rw [map_sub]
      change π.hom.app _ (E.obj.map (deckMap g).op x) - π.hom.app _ x = 0
      rw [π.hom.naturality_apply,hx,section_fixed,sub_self]
    obtain ⟨s,hs⟩ := (exactAt (act g x - x)).mp hz
    exact ⟨unitsOnCover K L s, (congrArg (i.hom.app (op T)) ((unitsOnCover K L).symm_apply_apply s)).trans hs⟩
  obtain ⟨u,hu⟩ := invariantLift_mod_units act comp inc (inj.comp (unitsOnCover K L).symm.injective) nat x stable
  refine ⟨x - inc u, ?_, hu⟩
  change (π.hom.app (op T)).hom (x - inc u) = _
  rw [map_sub]
  have zero : π.hom.app _ (inc u) = 0 := (exactAt _).mpr ⟨(unitsOnCover K L).symm u,rfl⟩
  rw [zero, sub_zero]

include ex in
/-- Every section of such a quotient lifts globally over the given field. -/
theorem unitsKernel_section_surjective : Function.Surjective (π.hom.app (op B)) := by
  intro z
  have : Epi π := ex.epi_g
  obtain ⟨L,x,hx⟩ := liftOnGalois K π z
  obtain ⟨y,hy,fixed⟩ := correctLift K L i π w ex z x hx
  obtain ⟨t,ht,_⟩ := descend_invariant_section K L E y fixed
  refine ⟨t,galoisRestriction_injective K L Q ?_⟩
  exact (π.hom.naturality_apply (toBase (galoisObject K L)).op t).symm.trans
    ((congrArg (π.hom.app _) ht).trans (hy.trans hx))

/-- Field Hilbert 90 expressed in the Ext cohomology of the unit sheaf
used for Kummer and for the generic fibre of the smooth curve. -/
theorem etaleUnits_H1_subsingleton : Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of K))) 1) := by
  let t : IsTerminal B := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)
  let D := ShortComplex.cokernelSequence (Injective.ι Gm)
  have hD : D.ShortExact := TauCeti.cokernelSequence_shortExact _
  have onto := unitsKernel_section_surjective K D.f D.g D.zero hD
  apply subsingleton_of_forall_eq 0
  intro c
  obtain ⟨a,rfl⟩ := Sheaf.H.δ_surjective hD 0 1 rfl (inferInstanceAs
    (Subsingleton (Sheaf.H.{0} (Injective.under Gm) 1))) c
  obtain ⟨b,hb⟩ := onto ((Sheaf.H.equiv₀ D.X₃ t) a)
  refine (Sheaf.H.exact_map_δ hD 0 1 rfl a).mpr ⟨(Sheaf.H.equiv₀ D.X₂ t).symm b,?_⟩
  apply (Sheaf.H.equiv₀ D.X₃ t).injective
  rw [← Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply, hb]

end DimensionGrowth.EtaleField
