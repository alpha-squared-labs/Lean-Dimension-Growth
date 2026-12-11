/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticBoundaryPurity
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticBoundaryPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantModuleSheafOpenDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.CitedInputs
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.DegreeZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperModuleBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.ImageDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IntegralModuleBaseChange

/-! The vanishing half of smooth-pair purity for finite local systems
over the ground field, including nonsplit boundary and coefficient sheaves. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] (N : ℕ) [NeZero N] (unit : IsUnit (N : k))
    {X Z : Scheme.{0}} [IsNoetherian X] [IsNormal X] [IsIntegral X]
    (p : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsClosedImmersion i]
    (e c : ℕ) [SmoothOfRelativeDimension (e+c) p] [SmoothOfRelativeDimension e (i ≫ p)]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (ZMod N) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (ZMod N) f
local notation "E" T:arg => unitSheaf (X := T) N

include unit p e in
/-- For any smooth closed pair of codimension c over a field with N
invertible, Ext from every boundary sheaf to every finite lisse
ℤ/N-sheaf vanishes below 2c on the original smooth integral variety. -/
theorem arithmeticSmoothClosed_ext_lisse (G : EtaleModules.{0,0} (ZMod N) Z)
    (L : EtaleModules.{0,0} (ZMod N) X)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N) X.smallEtaleTopology L)
    (q : ℕ) (hq : q < 2*c) : Subsingleton (Ext.{1} ((D i).obj G) L q) := by
  let O : X.Opens := ⟨(Set.range i.base)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : Nonempty O.toScheme := by
    by_contra! empty
    have onto : Function.Surjective i := fun x ↦ by
      by_contra hx
      exact empty.false (⟨x,hx⟩ : O.toScheme)
    have : Nonempty Z := ⟨(onto (genericPoint X)).choose⟩
    have eq := (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding,onto⟩).topologicalKrullDim_eq
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field e (i ≫ p),
      topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (e+c) p] at eq
    have : e = e+c := by exact_mod_cast eq
    omega
  let j := O.ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion O.ι)
  have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  let e₀ : (D j).obj (E O.toScheme) ≅ E X :=
    (constantModuleSheafOpenDirectImageIso (ZMod N) j (ModuleCat.of (ZMod N) (ULift.{1} (ZMod N)))).symm
  apply ext_lisse_vanish_of_finiteEtale_unit N _ (2*c) _ L loc q hq
  intro V v _ _ _ r hr
  let a := pullback.fst v i
  let b := pullback.snd v i
  let j' := pullback.fst v j
  let u := pullback.snd v j
  let sq := IsPullback.of_hasPullback v j
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace i
  have : CompactSpace (pullback v i : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace b
  have : SmoothOfRelativeDimension (e+c) (v ≫ p) := SmoothOfRelativeDimension.etale_comp _ v p
  have : SmoothOfRelativeDimension e (a ≫ v ≫ p) := by
    rw [← Category.assoc,pullback.condition,Category.assoc]
    exact SmoothOfRelativeDimension.etale_comp e b (i ≫ p)
  have : IsIso (etaleModuleBaseChange (ZMod N) j j' v u sq.w) :=
    isIso_etaleModuleBaseChange_of_isIso_smallEtaleBaseChangeAb (ZMod N) j j' v u sq
      (SmoothBaseChange.isIso_smallEtaleBaseChangeAb_of_flat SmoothBaseChange.flatReducedFibresBaseChange v j' u j sq)
  let baseIso := (asIso (etaleModuleBaseChange (ZMod N) j j' v u sq.w)).app (E O.toScheme)
  let zeroIso : (D j').obj (E (pullback v j)) ≅ E V := (D j').mapIso (pullUnit N u).symm ≪≫
    baseIso.symm ≪≫ (I v).mapIso e₀ ≪≫ pullUnit N v
  have compl' : Set.range j'.base = (Set.range a.base)ᶜ := by
    rw [component_range sq,component_range (IsPullback.of_hasPullback v i),show Set.range j.base = (Set.range i.base)ᶜ from O.range_ι,Set.preimage_compl]
  have := isIso_etaleModuleBaseChange_of_isIntegralHom (ZMod N) i a v b (IsPullback.of_hasPullback v i)
  exact Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source
    ((asIso (etaleModuleBaseChange (ZMod N) i a v b (pullback.condition))).app G).symm r
    (arithmeticSmoothClosed_ext_unit_of_complement k N unit (v ≫ p) a j' compl' zeroIso e c ((I b).obj G) r hr)

end DimensionGrowth.Fourier
