/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldHilbert90Restriction
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldSkyscraperCocycles
public import DimensionGrowth.Proofs.Algebra.FieldExtensions.FieldUnitTwoCocycleLift
import Mathlib.Tactic.Abel

/-! Cohomological Tsen on the full small étale site. Embed the units in
the skyscraper of their geometric stalk. Hilbert 90 lifts sections of
its quotient on each Galois cover. The multiplicative two-cocycle
obstruction vanishes by the crossed-product form of Tsen's theorem. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k K : Type) [Field k] [IsAlgClosed k] [Field K]
  [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
local notation "S" => Spec (CommRingCat.of K)
local notation "J" => (S).smallEtaleTopology
local notation "B" => baseObject S
local notation "Ab" => AddCommGrpCat.{0}
local notation "Gm" => etaleUnits S
local notation "Φ" => fieldPoint K
local notation "D" => ShortComplex.cokernelSequence ((Φ).skyscraperSheafAdjunction.unit.app (etaleUnits S))

private theorem sections_exact {X : Scheme.{0}} {F : ShortComplex (Sheaf X.smallEtaleTopology Ab)}
    (ex : F.ShortExact) (T : X.Etale) :
    Function.Exact (F.f.hom.app (op T)) (F.g.hom.app (op T)) := by
  let ev := sheafToPresheaf X.smallEtaleTopology Ab ⋙ (evaluation X.Etaleᵒᵖ Ab).obj (op T)
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (ex.exact.map_of_mono_of_preservesKernel ev ex.mono_f inferInstance)

private theorem sections_injective {X : Scheme.{0}} {F G : Sheaf X.smallEtaleTopology Ab}
    (f : F ⟶ G) [Mono f] (T : X.Etale) : Function.Injective (f.hom.app (op T)) :=
  (AddCommGrpCat.mono_iff_injective _).mp
    ((sheafToPresheaf X.smallEtaleTopology Ab ⋙ (evaluation X.Etaleᵒᵖ Ab).obj (op T)).map_mono f)

include k in
private theorem correctQuotientLift {E Q : Sheaf (J) Ab}
    (i : (D).X₃ ⟶ E) (π : E ⟶ Q) (w : i ≫ π = 0) (ex : (ShortComplex.mk i π w).ShortExact)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (z : Q.obj.obj (op B)) (x : E.obj.obj (op (galoisObject K L)))
    (hx : π.hom.app _ x = Q.obj.map (toBase _).op z) :
    ∃ y : E.obj.obj (op (galoisObject K L)), π.hom.app _ y = π.hom.app _ x ∧
      ∀ g, E.obj.map (deck K L g).op y = y := by
  let T := galoisObject K L
  let act (F : Sheaf (J) Ab) (g : L ≃ₐ[K] L) := (F.obj.map (deck K L g).op).hom
  have comp (F : Sheaf (J) Ab) (g h : L ≃ₐ[K] L) (v : F.obj.obj (op T)) :
      act F (g*h) v = act F g (act F h v) := by
    change F.obj.map (deck K L (g*h)).op v = _
    rw [deck_mul, op_comp, Functor.map_comp_apply]
  have : Mono ((Φ).skyscraperSheafAdjunction.unit.app Gm) := skyscraperUnit_mono K Gm
  have hD : (D).ShortExact := TauCeti.cokernelSequence_shortExact _
  have : Mono i := ex.mono_f
  let a := (D).f.hom.app (op T)
  let inc := a.hom.comp (unitsOnCover K L).symm.toAddMonoidHom
  let f := (D).g ≫ i
  let m := (f.hom.app (op T)).hom
  have onto := unitsKernel_etaleField_surjective K L (T.hom) (D).f (D).g (D).zero hD
  have ker (v : (D).X₂.obj.obj (op T)) : m v = 0 ↔ ∃ u, inc u = v := by
    change i.hom.app _ ((D).g.hom.app _ v) = 0 ↔ _
    have eq0 (s : (D).X₃.obj.obj (op T)) : i.hom.app _ s = 0 ↔ s = 0 :=
      ⟨fun h ↦ sections_injective i T (h.trans (i.hom.app _).hom.map_zero.symm),
        fun h ↦ h ▸ (i.hom.app _).hom.map_zero⟩
    rw [eq0]
    constructor
    · intro h
      obtain ⟨s,hs⟩ := (sections_exact hD T v).mp h
      exact ⟨unitsOnCover K L s, (congrArg a ((unitsOnCover K L).symm_apply_apply s)).trans hs⟩
    · rintro ⟨u,rfl⟩
      exact (sections_exact hD T _).mpr ⟨(unitsOnCover K L).symm u,rfl⟩
  have lift (g : L ≃ₐ[K] L) : ∃ b, m b = act E g x - x := by
    have hz : π.hom.app _ (act E g x - x) = 0 := by
      change (π.hom.app _).hom (_ - x) = 0
      rw [map_sub]
      change π.hom.app _ (E.obj.map (deck K L g).op x) - π.hom.app _ x = 0
      rw [π.hom.naturality_apply,hx,section_fixed,sub_self]
    obtain ⟨s,hs⟩ := (sections_exact ex T _).mp hz
    obtain ⟨b,rfl⟩ := onto s
    exact ⟨b,hs⟩
  choose b hb using lift
  have nat (g : L ≃ₐ[K] L) (v : (D).X₂.obj.obj (op T)) :
      m (act (D).X₂ g v) = act E g (m v) := f.hom.naturality_apply _ _
  have defect (g h : L ≃ₐ[K] L) : ∃ u, inc u = act (D).X₂ g (b h) - b (g*h) + b g := by
    apply (ker _).mp
    rw [map_add,map_sub,nat,hb,hb,hb,comp,map_sub]
    abel
  have equivariant (g : L ≃ₐ[K] L) (u : Lˣ) :
      act (D).X₂ g (inc (.ofMul u)) = inc (.ofMul (g • u)) :=
    ((D).f.hom.naturality_apply (deck K L g).op _).symm.trans
      (congrArg a (unitsOnCover_action K L g u))
  obtain ⟨t,ht⟩ := cocycleLift_mod_units k (act (D).X₂) (comp _) inc
    ((sections_injective (D).f T).comp (unitsOnCover K L).symm.injective) equivariant b defect
  have primitive : ∃ v : (D).X₂.obj.obj (op T), ∀ g, b g - inc (t g) = act (D).X₂ g v - v :=
    skyscraper_cocycle_coboundary K L _ (fun g ↦ b g - inc (t g)) ht
  obtain ⟨v,hv⟩ := primitive
  refine ⟨x - m v,?_,fun g ↦ ?_⟩
  · change (π.hom.app _).hom (_ - _) = _
    have vanish : (π.hom.app (op T)).hom (m v) = 0 :=
      (sections_exact ex T (m v)).mpr ⟨(D).g.hom.app _ v,rfl⟩
    rw [map_sub, vanish, sub_zero]
  · have eq := congrArg m (hv g)
    rw [map_sub, map_sub, hb, (ker _).mpr ⟨t g,rfl⟩,sub_zero,nat] at eq
    change act E g (x - m v) = _
    rw [map_sub]
    calc
      _ = (act E g x - x) - (act E g (m v) - m v) + (x - m v) := by abel
      _ = _ := by rw [eq,sub_self,zero_add]

include k in
/-- For any finite extension of a one-variable rational function field
over an algebraically closed field the actual étale unit sheaf has H²=0. -/
theorem etaleUnits_H2_subsingleton : Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of K))) 2) := by
  let t : IsTerminal B := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)
  have : Mono ((Φ).skyscraperSheafAdjunction.unit.app Gm) := skyscraperUnit_mono K Gm
  have hD : (D).ShortExact := TauCeti.cokernelSequence_shortExact _
  let A := ShortComplex.cokernelSequence (Injective.ι (D).X₃)
  have hA : A.ShortExact := TauCeti.cokernelSequence_shortExact _
  have onto : Function.Surjective (A.g.hom.app (op B)) := by
    intro z
    have : Epi A.g := hA.epi_g
    obtain ⟨L,x,hx⟩ := liftOnGalois K A.g z
    obtain ⟨y,hy,fixed⟩ := correctQuotientLift k K A.f A.g A.zero hA L z x hx
    obtain ⟨s,hs,_⟩ := descend_invariant_section K L A.X₂ y fixed
    exact ⟨s,galoisRestriction_injective K L A.X₃
      ((A.g.hom.naturality_apply _ s).symm.trans ((congrArg (A.g.hom.app _) hs).trans (hy.trans hx)))⟩
  apply subsingleton_of_forall_eq 0
  intro c
  obtain ⟨a,rfl⟩ := Sheaf.H.δ_surjective hD 1 2 rfl (skyscraper_positiveCohomology (Φ) _ 1) c
  obtain ⟨u,rfl⟩ := Sheaf.H.δ_surjective hA 0 1 rfl
    (inferInstanceAs (Subsingleton (Sheaf.H.{0} (Injective.under (D).X₃) 1))) a
  obtain ⟨s,hs⟩ := onto ((Sheaf.H.equiv₀ A.X₃ t) u)
  have zero : Sheaf.H.δ hA 0 1 rfl u = 0 := by
    apply (Sheaf.H.exact_map_δ hA 0 1 rfl u).mpr
    refine ⟨(Sheaf.H.equiv₀ A.X₂ t).symm s, (Sheaf.H.equiv₀ A.X₃ t).injective ?_⟩
    rw [← Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply, hs]
  rw [zero,map_zero]

end DimensionGrowth.EtaleField
