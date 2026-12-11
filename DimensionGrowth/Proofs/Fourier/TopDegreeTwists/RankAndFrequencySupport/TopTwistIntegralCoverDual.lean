/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierOddDegreeRetract
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoverTopTrace
import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverInverseDeck
import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationScalarSections

/-! An irreducible Artin–Schreier cover forces every scalar functional on
a nontrivial character summand to vanish, for arbitrary field coefficients. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [Field S]

/-- Every scalar functional on the represented sheaf of an irreducible
cover is unchanged by an endomorphism of that cover. -/
theorem integralCover_scalarFunctional_fixed {Y : Scheme.{0}} (V : Y.Etale) [IrreducibleSpace V.left]
    (N : ModuleCat.{0} S) (d : V ⟶ V)
    (a : coverPermutationSheaf S V ⟶ (constantSheaf Y.smallEtaleTopology (ModuleCat S)).obj N) :
    (freeSections S Y ⋙ presheafToSheaf _ _).map d ≫ a=a := by
  let G := (constantSheaf Y.smallEtaleTopology (ModuleCat S)).obj N
  let v := coverBasisSection S (𝟙 V)
  apply (coverPermutationForms V G).injective
  change a.hom.app (op V) (((freeSections S Y ⋙ presheafToSheaf _ _).map d).hom.app (op V) v) = a.hom.app (op V) v
  have moved := coverBasisSection_map S d (𝟙 V)
  have pull := coverBasisSection_restrict S (𝟙 V) d
  rw [Category.id_comp] at moved
  rw [Category.comp_id] at pull
  rw [show ((freeSections S Y ⋙ presheafToSheaf _ _).map d).hom.app (op V) v=_ from moved,←pull,
    a.hom.naturality_apply]
  obtain ⟨s,hs⟩ := constantSection_surjective_of_irreducible N V (a.hom.app (op V) v)
  exact hs ▸ constantSection_restrict N d s

/-- On a connected integral additive torsor, the actual character sheaf
has no nonzero morphism into a constant coefficient module. -/
theorem topTwistIntegralCover_toConstant_zero {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
    (r : A) (et : Algebra.Etale A (Cover k r)) [IsDomain (Cover k r)]
    (ψ : AddChar k S) (nt : ψ≠1) (M : ModuleCat.{0} S)
    (a : characterSheaf r et ψ ⟶ (constantSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat S)).obj M) : a=0 := by
  let Y := Spec (.of A)
  let V := siteObject k r et
  have : IrreducibleSpace V.left := inferInstanceAs (IrreducibleSpace (Spec (.of (Cover k r))))
  let F := freeSections S Y
  let Q := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{0} S)
  let N := normEnd r et ψ
  let u := factorThruImage N
  let b := Q.map u ≫ a
  obtain ⟨t,ht⟩ := AddChar.ne_one_iff.mp nt
  let d := siteDeck k r et t
  have eq : (ψ t • F.map d) ≫ u=u := by
    apply (cancel_mono (image.ι N)).mp
    rw [Category.assoc,image.fac]
    exact weightedDeck_norm r et ψ t
  have fixed := integralCover_scalarFunctional_fixed V M d b
  have scaled : ψ t • b=b := by
    calc
      ψ t • b = ψ t • (Q.map (F.map d) ≫ b) := congrArg (ψ t • ·) fixed.symm
      _ = Q.map (ψ t • F.map d) ≫ Q.map u ≫ a := by rw [Functor.map_smul,Linear.smul_comp]
      _ = b := by rw [←Q.map_comp_assoc,eq]
  have zero : (ψ t-1) • b=0 := by rw [sub_smul,one_smul,scaled,sub_self]
  have bz : b=0 := (smul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ht)
  exact (cancel_epi (Q.map u)).mp (bz.trans Limits.comp_zero.symm)

end DimensionGrowth
