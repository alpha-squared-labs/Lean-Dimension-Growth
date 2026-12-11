/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierSharedOpenProperModel
public import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ToProjectiveLine
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineDimension
import StacksFrontier.Topology.Dimension.LocalKrullDim

/-! A proper model over the projective line for the ordinary binary top group.
Closing the graph of a partial map changes the model by a proper morphism
with two relative affine charts. Its geometric fibres over the projective
line have dimension strictly below the input dimension. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

/-- Relative dimension bounds on ordinary fibres also bound the fibres
over all extensions of residue fields, by invariance of local fibre dimension. -/
theorem fourierGeometricFibreDimension {A B : Scheme.{0}} (f : A ⟶ B) [LocallyOfFiniteType f]
    (n : ℕ) (bound : ∀ b, topologicalKrullDim (f.fiber b) ≤ n)
    {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ B) : topologicalKrullDim (pullback f t : Scheme.{0}) ≤ n := by
  let X := pullback f t
  let p := pullback.snd f t
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun x ↦ ?_
  have all : (p : X → Spec (.of Ω)) ⁻¹' {p x} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Subsingleton.elim (p z) (p x)
  let e : X ≃ₜ ((p : X → Spec (.of Ω)) ⁻¹' {p x}) :=
    (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr all.symm)
  rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim, topologicalKrullDimAt_eq_of_homeomorph e x]
  apply (topologicalKrullDimAt_fiber_asFiber_eq_preimage p x).symm.trans_le
  rw [topologicalKrullDimAt_fiber_eq_of_isPullback (IsPullback.of_hasPullback f t) x]
  exact (topologicalKrullDimAt_le_topologicalKrullDim _).trans (bound _)

section Charts
variable {B X P S : Scheme.{0}} (p : X ⟶ S) (q : P ⟶ S) (c : B ⟶ pullback p q) [IsAffineHom c]
local notation "s" => pullback.snd p q
local notation "b" => pullback.fst p q

/-- A relatively affine open of the target supplies a relatively affine chart
on every closed graph in the product. -/
theorem fourierGraph_relativeAffineChart (O : P.Opens) [IsAffineHom (O.ι ≫ q)] :
    IsAffineHom ((c ⁻¹ᵁ ((s) ⁻¹ᵁ O)).ι ≫ (c ≫ (b))) := by
  let T := (s) ⁻¹ᵁ O
  have : IsAffineHom (T.ι ≫ (b)) := MorphismProperty.of_isPullback
    ((isPullback_morphismRestrict (s) O).paste_vert (IsPullback.of_hasPullback p q).flip) ‹IsAffineHom (O.ι ≫ q)›
  have hc : IsAffineHom (c ∣_ T) := MorphismProperty.of_isPullback (isPullback_morphismRestrict c T).flip ‹IsAffineHom c›
  have eq : (c ∣_ T) ≫ (T.ι ≫ (b)) = (c ⁻¹ᵁ T).ι ≫ (c ≫ (b)) := by
    rw [← Category.assoc,morphismRestrict_ι,Category.assoc]
  exact eq ▸ (inferInstanceAs (IsAffineHom ((c ∣_ T) ≫ (T.ι ≫ (b)))))
end Charts

/-- Every positive-dimensional integral proper variety has a proper integral model
mapping dominantly to the projective line. The ordinary binary top group is
preserved and all geometric fibres have dimension at most the input dimension minus one. -/
theorem fourierProperPencilModel {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (.of K)) [IsProper p]
    (e : ℕ) (dim : topologicalKrullDim X = (e+1 : ℕ)) :
    ∃ (B : Scheme.{0}) (_ : IsIntegral B) (h : B ⟶ X) (_ : IsProper h) (_ : IsBirational h)
      (f : B ⟶ projectiveLine K) (_ : IsProper f) (_ : IsDominant f),
      h ≫ p = f ≫ (projectiveLine K ↘ Spec (.of K)) ∧ topologicalKrullDim B = (e+1 : ℕ) ∧
      (∀ {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ projectiveLine K), topologicalKrullDim (pullback f s : Scheme.{0}) ≤ e) ∧
      Nonempty (fourierOrdinaryConstantBinary X (2*(e+1)) ≃+ fourierOrdinaryConstantBinary B (2*(e+1))) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have pos : 1 ≤ topologicalKrullDim X := by rw [dim]; exact_mod_cast Nat.le_add_left 1 e
  obtain ⟨U,g,dense,dom,hOver⟩ := Stacks.Chow.exists_isDominant_partialMap_to_projectiveLine p pos
  let q : projectiveLine K ⟶ Spec (.of K) := projectiveLine K ↘ Spec (.of K)
  have : IsProper q := projectiveLine_isProper_inst K
  let B := OpenGraphClosure.closure p q U g hOver
  let c := OpenGraphClosure.closureι p q U g hOver
  let h := OpenGraphClosure.projection p q U g hOver
  let f := OpenGraphClosure.secondProjection p q U g hOver
  have : IsIntegral B := OpenGraphClosure.isIntegral_closure p q U g hOver dense
  have : IsProper h := OpenGraphClosure.isProper_projection p q U g hOver
  have : IsProper f := OpenGraphClosure.isProper_secondProjection p q U g hOver
  have : IsDominant f := OpenGraphClosure.isDominant_secondProjection p q U g hOver
  have : Nonempty U := dense.nonempty.to_subtype
  let a := pullback.snd h U.ι
  have : IsIso a := OpenGraphClosure.isIso_projection_restrict p q U g hOver
  let v := inv a ≫ pullback.fst h U.ι
  have cart : IsPullback (𝟙 U.toScheme) v U.ι h := by
    apply (IsPullback.of_hasPullback h U.ι).flip.of_iso (asIso a) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    all_goals simp [v,a]
  have bir : IsBirational h := by
    have res : IsIso (h ∣_ U) := by
      have : IsIso ((pullbackRestrictIsoRestrict h U).hom ≫ (h ∣_ U)) := by
        rw [pullbackRestrictIsoRestrict_hom_morphismRestrict]; exact ‹IsIso a›
      exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict h U).hom _
    have hit : ((h ⁻¹ᵁ U : B.Opens) : Set B).Nonempty := by
      obtain ⟨x,hx⟩ := dense.nonempty
      exact ⟨v ⟨x,hx⟩, (congrArg (fun g : U.toScheme ⟶ X ↦ g ⟨x,hx⟩ ∈ U) cart.w).mp hx⟩
    apply isBirational_of_isIso_morphismRestrict h U res
    · intro z hz
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hz
      exact hz ▸ ((genericPoint_spec B).mem_open_set_iff (h ⁻¹ᵁ U).isOpen).mpr (by simpa using hit)
    · intro z hz
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hz
      exact hz ▸ ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using dense.nonempty)
  let O := (projectiveLineXChart K).opensRange
  let T := (projectiveLineYChart K).opensRange
  have : IsAffine O.toScheme := isAffineOpen_opensRange _
  have : IsAffine T.toScheme := isAffineOpen_opensRange _
  let pre (Z : (projectiveLine K).Opens) := c ⁻¹ᵁ ((pullback.snd p q) ⁻¹ᵁ Z)
  have : IsAffineHom ((pre O).ι ≫ h) := fourierGraph_relativeAffineChart p q c O
  have : IsAffineHom ((pre T).ι ≫ h) := fourierGraph_relativeAffineChart p q c T
  have cov : pre O ⊔ pre T = ⊤ := by
    change f ⁻¹ᵁ (O ⊔ T) = ⊤
    rw [show O ⊔ T = ⊤ from fourierRelativeLine_chartCover K]; rfl
  have dimB := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K (h ≫ p) v
    (v.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _))).trans (U.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim.le)
  have denseU : DenseRange U.ι := by rw [DenseRange,Scheme.Opens.range_ι]; exact dense
  have dimEq := dimB.antisymm (dim.symm.trans_le ((topologicalKrullDim_le_of_isOpenImmersion_of_denseRange
    K p U.ι denseU).trans v.isOpenEmbedding.isInducing.topologicalKrullDim_le))
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace (h ≫ p)
  have : IsNoetherian B := { __ := LocallyOfFiniteType.isLocallyNoetherian (h ≫ p) }
  have : JacobsonSpace (projectiveLine K) := LocallyOfFiniteType.jacobsonSpace q
  have nontriv : ¬ Subsingleton (projectiveLine K) :=
    Stacks.Chow.not_subsingleton_of_one_le_topologicalKrullDim (by rw [topologicalKrullDim_projectiveLine K])
  refine ⟨B,‹_›,h,‹_›,bir,f,‹_›,‹_›, by
    change (c ≫ _) ≫ p = (c ≫ _) ≫ q
    simp only [Category.assoc,pullback.condition], dimEq, ?_, ?_⟩
  · intro Ω _ t
    apply fourierGeometricFibreDimension f e _ t
    exact fun z ↦ le_natCast_of_add_one_le ((topologicalKrullDim_fiber_add_one_le_of_isDominant f nontriv z).trans dimB)
  · exact fourierTwoChartSharedOpenTop v U.ι h cart (pre O) (pre T) cov p e dim.le

/-- The ordinary test restricted to proper dominant maps to the projective line
whose geometric fibres have dimension at most e. -/
def FourierProperPencilBinaryTop (K : Type) [Field K] (e : ℕ) : Prop :=
  ∀ (B : Scheme.{0}) [IsIntegral B] (f : B ⟶ projectiveLine K) [IsProper f] [IsDominant f],
    topologicalKrullDim B = (e+1 : ℕ) →
    (∀ {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ projectiveLine K), topologicalKrullDim (pullback f s : Scheme.{0}) ≤ e) →
    Finite (fourierOrdinaryConstantBinary B (2*(e+1))) ∧ Nat.card (fourierOrdinaryConstantBinary B (2*(e+1))) ≤ 2

/-- In each positive dimension it suffices to bound ordinary top cohomology on
the models fibred over the line; no separate compactification comparison is assumed. -/
theorem fourierProperOrdinary_iff_pencil {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)] (e : ℕ) :
    FourierProperOrdinaryBinaryTop K (e+1) ↔ FourierProperPencilBinaryTop K e := by
  let q := projectiveLine K ↘ Spec (.of K)
  have : IsProper q := projectiveLine_isProper_inst K
  constructor
  · intro top B _ f _ _ dim _
    exact top B (f ≫ q) dim
  · intro pencil X _ p _ dim
    obtain ⟨B,integral,h,properH,bir,f,properF,dominant,_,dimB,fibres,⟨cmp⟩⟩ := fourierProperPencilModel p e dim
    obtain ⟨fin,small⟩ := pencil B f dimB fibres
    exact ⟨Finite.of_injective cmp cmp.injective, (Nat.card_congr cmp.toEquiv).trans_le small⟩

/-- The geometric input in `Claim.fourierSupport` can be tested on proper dominant pencils,
over the same algebraic closures of finite fields as the original statement. -/
theorem geometricRanks_fourierSupport_of_properPencilTop (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierProperPencilBinaryTop (Alg k) (e+1)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_normalProperTop E ι fourier
  intro k _ _ odd e
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  exact (fourierProperBinary_iff_normal (K := Alg k) (e+1)).mp ((fourierProperOrdinary_iff_pencil (e+1)).mpr (top k odd e))

end DimensionGrowth
