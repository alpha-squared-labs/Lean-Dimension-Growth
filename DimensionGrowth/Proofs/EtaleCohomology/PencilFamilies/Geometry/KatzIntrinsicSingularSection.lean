/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilRegular
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.AlgebraicGeometry.AmplePullbackCovering.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.RingTheory.RegularLocalRing.Criteria
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.KrullDimension.Regular

/-! The projective cut and local regularity arguments in Katz, Lemma 12 (p. 885).
The zero-dimensional case includes loci disjoint from the hyperplane. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Ample
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A principal closed immersion between Noetherian local rings of the indicated
dimension drop lifts regularity from the cut. No injectivity of multiplication
by the defining equation is required for this implication. -/
theorem regularLocal_of_principal_cut {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing S]
    (g : R →+* S) (surj : Function.Surjective g) (principal : (RingHom.ker g).IsPrincipal)
    (dim : ringKrullDim S + 1 ≤ ringKrullDim R) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hk : (RingHom.ker g).spanFinrank ≤ 1 := by
    by_cases h : RingHom.ker g = ⊥
    · simp [h]
    · exact ((Submodule.spanFinrank_eq_one_iff _).2 ⟨principal, h⟩).le
  have h := (key_generator_bound R S g surj).trans (Nat.add_le_add_right hk _)
  calc
    (↑(IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤
        ↑(1 + (IsLocalRing.maximalIdeal S).spanFinrank) := by exact_mod_cast h
    _ = ringKrullDim S + 1 := by rw [add_comm, Nat.cast_add, IsRegularLocalRing.spanFinrank_maximalIdeal]; simp
    _ ≤ ringKrullDim R := dim

open scoped Pointwise in
/-- A single equation lowers the dimension of a Noetherian local ring by at most one. -/
theorem local_dimension_le_principal_quotient {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [Nontrivial S] (g : R →+* S) (surj : Function.Surjective g)
    (principal : (RingHom.ker g).IsPrincipal) : ringKrullDim R ≤ ringKrullDim S + 1 := by
  obtain ⟨a, ha⟩ := principal
  change RingHom.ker g = Ideal.span {a} at ha
  have hker := IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top g)
  have hmem : a ∈ IsLocalRing.maximalIdeal R := hker (ha ▸ Ideal.subset_span (Set.mem_singleton a))
  have bound := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hmem
  have span : a • (⊤ : Ideal R) = Ideal.span {a} := by simp [← Submodule.ideal_span_singleton_smul]
  rw [span, ← ha, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective surj)] at bound
  exact bound

/-- The fixed base section inside every member has the same ideal, even
when the ambient local ring has embedded primes. -/
theorem pencil_fixed_section_ideal {R : Type*} [CommRing R] (h l g t : R) :
    Ideal.span {h - t*l*g, l} = Ideal.span {h, l} := by
  ext x
  rw [Ideal.mem_span_pair, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b - a*t*g, by ring⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b + a*t*g, by ring⟩

/-- At a point of the fixed section, regularity of that section lifts to
the member whenever the fixed section has the expected local codimension.
The equation may be written in any local frame of the line bundles. -/
theorem pencilMember_regularLocal_of_fixed_section {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (h l g t : R)
    [IsRegularLocalRing (R ⧸ Ideal.span {h, l})]
    (dim : ringKrullDim (R ⧸ Ideal.span {h, l}) + 1 ≤ ringKrullDim (R ⧸ Ideal.span {h - t*l*g})) :
    IsRegularLocalRing (R ⧸ Ideal.span {h - t*l*g}) := by
  let I := Ideal.span {h - t*l*g}
  let J := Ideal.span {h, l}
  have hJ : J = I ⊔ Ideal.span {l} :=
    (pencil_fixed_section_ideal h l g t).symm.trans (Ideal.span_insert _ _)
  have incl : I ≤ J := hJ ▸ le_sup_left
  let p := Ideal.Quotient.factor incl
  have : Nontrivial (R ⧸ I) := Function.Surjective.nontrivial (Ideal.Quotient.factor_surjective incl)
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply regularLocal_of_principal_cut p (Ideal.Quotient.factor_surjective incl) _ dim
  change (RingHom.ker (Ideal.Quotient.factor incl)).IsPrincipal
  rw [Ideal.Quotient.factor_ker, hJ, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
    Ideal.map_span, Set.image_singleton]
  infer_instance

/-- A hyperplane cut bounds the dimension of an arbitrary proper scheme,
including its zero-dimensional components and the empty cut. -/
theorem dimension_le_ample_cut {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X A) (L : Γ(A, ⊤)) :
    topologicalKrullDim X ≤ max 0 (topologicalKrullDim ((nonvanishingLocus A L)ᶜ : Set X) + 1) := by
  rw [topologicalKrullDim_eq_iSup_irreducibleComponents X]
  refine iSup_le fun C => iSup_le fun hC => ?_
  by_cases pos : 0 < topologicalKrullDim C
  · exact (component_dim_le_section_add_one f A ample L C hC pos).trans
      ((add_le_add_left (topologicalKrullDim_le_of_subset Set.inter_subset_right) 1).trans (le_max_right _ _))
  · exact (le_of_not_gt pos).trans (le_max_left _ _)

/-- Katz's dimension step for a closed locus inside a proper scheme. A bound on the
intersection with one ample hyperplane controls the whole closed locus. -/
theorem closedLocus_dimension_le_ample_cut {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X A) (L : Γ(A, ⊤)) (I : X.IdealSheafData) :
    topologicalKrullDim (I.support : Set X) ≤
      max 0 (topologicalKrullDim ((I.support : Set X) ∩ (nonvanishingLocus A L)ᶜ : Set X) + 1) := by
  let i := I.subschemeι
  let M := Stacks.AmpleLocallyClosed.pullbackModule i A
  let s := Stacks.NonvanishingPullback.pullbackGlobalSection i A L
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace i
  have : IsNoetherian I.subscheme := {}
  have amp : IsAmple I.subscheme M :=
    Stacks.AmplePullbackCovering.isAmple_modulePullback_of_immersion_or_isEmbedding i A ample
      (Or.inl ⟨inferInstance, inferInstance⟩)
  let emb := i.isClosedEmbedding.isEmbedding
  have hd : topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set X) :=
    emb.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans
      (congrArg (fun Z : Set X => topologicalKrullDim Z) I.range_subschemeι)
  rw [← hd]
  apply (dimension_le_ample_cut (i ≫ f) M amp s).trans
  apply max_le_max_left
  apply add_le_add_left
  apply (emb.homeomorphImage ((nonvanishingLocus M s)ᶜ : Set I.subscheme)).isHomeomorph.topologicalKrullDim_eq.le.trans
  apply topologicalKrullDim_le_of_subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨I.range_subschemeι ▸ Set.mem_range_self x,
    fun h => hx ((Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff i A L x).mpr h)⟩

end DimensionGrowth.Katz
