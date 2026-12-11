/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseLissePurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IntegralModuleBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.FiniteEtaleExt
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! Cohomological purity for arbitrary finite locally constant targets
and sources carried by a smooth closed subscheme. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (N : ℕ) [NeZero N] {X : Scheme.{0}}
local notation "Λ" => ZMod N
local notation "A" => EtaleModules.{0,0} Λ X
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f

/-- Vanishing into the unit after finite étale pullback gives vanishing
in the same range into every finite locally constant target. -/
theorem ext_lisse_vanish_of_finiteEtale_unit [IsIntegral X] [IsNormal X] [IsNoetherian X]
    (P : A) (bound : ℕ)
    (unit : ∀ {V : Scheme.{0}} (v : V ⟶ X) [IsFinite v] [Etale v] [Surjective v],
      ∀ n < bound, Subsingleton (Ext.{1} ((I v).obj P) (unitSheaf (X := V) N) n))
    (L : A) (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology L)
    (q : ℕ) (hq : q < bound) : Subsingleton (Ext.{1} P L q) := by
  obtain ⟨T,ft,ne,M,fg,⟨triv⟩⟩ := exists_finiteEtale_trivialization
    (isGeometricallyUnibranch_of_isNormal (X := X)) loc
  let v : T.left ⟶ X := T.hom
  have : Etale v := T.prop
  have : IsFinite v := ft
  have : Surjective v := ⟨by
    rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨v.isClosedMap.isClosed_range,v.isOpenMap.isOpen_range⟩ (Set.range_nonempty _)⟩
  have constant := ext_constant_vanish_of_unit N ((I v).obj P) bound (unit v) M fg q hq
  have : Subsingleton (Ext.{1} ((I v).obj P) ((I v).obj L) q) :=
    Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target
      (etaleModuleInverseImageIsoConstantOfOverPullback T Λ L M triv).symm q constant
  have direct : Subsingleton (Ext.{1} P ((D v).obj ((I v).obj L)) q) :=
    (extDirectImageAddEquiv Λ v P ((I v).obj L) q).injective.subsingleton
  let u := (etaleModuleInverseImageAdj.{0,0} Λ v).unit.app L
  have : Mono u := mono_etaleModuleInverseImageAdj_unit_app Λ v L
  match q with
  | 0 =>
    have : Subsingleton (P ⟶ (D v).obj ((I v).obj L)) := (Ext.mk₀_bijective _ _).1.subsingleton
    have : Subsingleton (P ⟶ L) := (show Function.Injective (fun f : P ⟶ L ↦ (f ≫ u : P ⟶ (D v).obj ((I v).obj L)))
      from fun _ _ eq ↦ (cancel_mono u).1 eq).subsingleton
    exact Ext.homEquiv₀.subsingleton
  | n+1 =>
    let S := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
    have seq : S.ShortExact := ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)⟩
    have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ Λ u loc
      (isFiniteTypeLocallyConstant_directImage_inverseImage Λ v L loc)
    have : Subsingleton (Ext.{1} P S.X₃ n) :=
      ext_lisse_vanish_of_finiteEtale_unit P bound unit _ lc n (by omega)
    have : Subsingleton (Ext.{1} P S.X₂ (n+1)) := direct
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₁ P seq x (Subsingleton.elim _ _) rfl
    simpa [Subsingleton.elim y 0] using hy.symm
termination_by q

/-- For a smooth closed pair of codimension c, Ext into any finite
locally constant sheaf vanishes below 2c, for arbitrary sources on the
closed subscheme and all invertible cyclic moduli. -/
theorem smoothClosed_ext_lisse_below_codimension (k : Type) [Field k] [IsAlgClosed k]
    (hi : IsUnit (N : k)) [IsIntegral X] [IsNormal X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) {Z : Scheme.{0}} [CompactSpace Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (e c : ℕ)
    [SmoothOfRelativeDimension (e+c) p] [SmoothOfRelativeDimension e (i ≫ p)]
    (G : EtaleModules.{0,0} Λ Z) (L : A)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology L)
    (q : ℕ) (hq : q < 2*c) : Subsingleton (Ext.{1} ((D i).obj G) L q) := by
  apply ext_lisse_vanish_of_finiteEtale_unit N _ (2*c) _ L loc q hq
  intro V v _ _ _ n hn
  let a := pullback.fst v i
  let b := pullback.snd v i
  let sq := IsPullback.of_hasPullback v i
  have : CompactSpace (pullback v i : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace b
  have : SmoothOfRelativeDimension (e+c) (v ≫ p) := SmoothOfRelativeDimension.etale_comp _ _ _
  have : SmoothOfRelativeDimension e (a ≫ v ≫ p) := by
    rw [← Category.assoc,sq.w,Category.assoc]
    exact SmoothOfRelativeDimension.etale_comp e b (i ≫ p)
  have bc := isIso_etaleModuleBaseChange_of_isIntegralHom Λ i a v b sq
  exact Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source
    ((asIso (etaleModuleBaseChange Λ i a v b sq.w)).app G).symm n
    (smoothClosed_ext_unit_below_codimension k (v ≫ p) N hi a e c ((I b).obj G) n hn)

end DimensionGrowth.Fourier
