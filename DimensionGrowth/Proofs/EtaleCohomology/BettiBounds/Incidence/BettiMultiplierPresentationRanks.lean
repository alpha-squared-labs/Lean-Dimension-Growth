/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiEquationOrderTransport
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTensorLift
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierKernelTower

/-! Compute the ranks on the compactification of a displayed equation
model directly from its additive and signed ambient multiplier phases. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MonoidalCategory
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EllipticArtinSchreier Stacks.ArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (S : CommAlgCat.{0} L) (v : Ω →ₐ[L] S)
    (r : ℕ) (a : Fin r → S) (b : S)
local notation "O" => ↥(characterOrder ι ψ)
local notation "base" A:arg => Spec (CommRingCat.of A)
local notation "A" => ↥(multiplierRing S r)
local notation "Z" => ↥(multiplierZeroRing r S a)
local notation "z" => multiplierZeroMap r S a
local notation "π" => multiplierSpec (multiplierGround S r)
local notation "i" => multiplierSpec (z)
local notation "g" => multiplierSpec (V := CommAlgCat.of L Ω) v
local notation "D" x:arg => orderTraceDiagram ι ψ L x
local notation "liftMod" Q:arg => sheafCompose (base Q).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "pb" f:arg => arithmeticPullback f (ModuleCat.{0} (O))
local notation "Tx" => ((D (multiplierLinearPhase r a b)) ⋙ liftMod (A))
local notation "Tz" => ((D ((z) b)) ⋙ liftMod (Z))

variable [Nontrivial ↥(multiplierRing S r)] [Nontrivial ↥(multiplierZeroRing r S a)]
    [IsNoetherian (Spec (.of ↥(multiplierZeroRing r S a)))]
    [LocallyOfFiniteType (multiplierSpec (V := CommAlgCat.of L Ω) (W := S) v)]
    {Q : Type} [CommRing Q] [Nontrivial Q] [Algebra L Q] {X : Scheme.{0}} {f : X ⟶ Spec (.of Ω)}
    (C : TauCeti.Compactification f) (w : X ⟶ Spec (.of Q)) (s : Spec (.of ↥(multiplierZeroRing r S a)) ⟶ X) [IsIso s]
    (baseEq : s ≫ f = multiplierSpec (multiplierZeroMap r S a) ≫ multiplierSpec (V := CommAlgCat.of L Ω) (W := S) v)
    (φ : Q →ₐ[L] multiplierZeroRing r S a) (fac : s ≫ w = Spec.map (CommRingCat.ofHom φ.toRingHom))
    (t : Q) (ht : φ t = multiplierZeroMap r S a b)

private def presentationPullback (T : ℕᵒᵖ ⥤ ModSheaf (base Q) (O)) :
    (T ⋙ pb w) ⋙ pb s ≅ T ⋙ pb (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
  Functor.isoWhiskerLeft T ((arithmeticPullbackComp (ModuleCat.{0} (O)) s w).symm ≪≫
    eqToIso (congrArg (fun f ↦ pb f) fac))

include odd nt baseEq fac ht in
/-- The compactification and tower on the left are those of the finite
model. On the right there are only multiplier variables and a single phase. -/
theorem additivePresentationRank (d : ℕ) (jx : CompactificationOf (Over.mk ((π) ≫ (g)))) :
    orderSystemRank ι ψ C.j d ((D t) ⋙ pb w) =
      multiplierCompactOrderRank ι ψ ((π) ≫ (g)) jx ((d:ℤ)+2*r) (Tx) := by
  let B := BigEtaleSite.ofSet ({base (Polynomial L)} : Set Scheme.{0})
  obtain ⟨o⟩ := nonempty_finiteEtaleFiber_cover L (Polynomial.X : Polynomial L) (affineLineOrigin L)
  have : LocallyOfFiniteType (affineLineStructureMap L) := locallyOfFiniteType_specPolynomial L
  let j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)) := Nonempty.some IsCofiltered.nonempty
  let C' := C.precomp s baseEq
  let e := presentationPullback ι ψ L S r a w s φ fac (D t) ≪≫ orderPhaseDiagram_pullback ι ψ L φ t ((z) b) ht odd
  let h := projectMultiplierAbsoluteTowerIso ι ψ L B o j₀ odd nt Ω S v r a b d jx (EndpointOrthogonality.stacksCompactification C')
  exact (orderSystemRank_precomp ι ψ C s baseEq d _ _ e).trans
    ((orderSystemRank_eq_multiplierRank ι ψ C' d _).trans (multiplierCompactOrderRank_congr ι ψ _ _ _ _ _ _ _ _ h).symm)

include odd nt baseEq fac ht in
/-- The same comparison uses the sign sheaf on the finite model, whenever
its unit is the restriction of a unit of the chosen ambient chart. -/
theorem signedPresentationRank [Nontrivial S] (d : ℕ) (jx : CompactificationOf (Over.mk ((π) ≫ (g))))
    (u : S) (unit : IsUnit u) (et : Algebra.Etale S (KummerSign.Cover u))
    (u₀ : Q) (et₀ : Algebra.Etale Q (KummerSign.Cover u₀)) (hu : φ u₀ = (z) u) :
    let N := (liftMod S).obj (KummerSign.signSheaf u et (O))
    orderSystemRank ι ψ C.j d (((D t) ⋙ tensorCoefficientRight (KummerSign.signSheaf u₀ et₀ (O))) ⋙ pb w) =
      multiplierCompactOrderRank ι ψ ((π) ≫ (g)) jx ((d:ℤ)+2*r)
        ((Tx) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (π)).obj N)) := by
  let B := BigEtaleSite.ofSet ({base (Polynomial L)} : Set Scheme.{0})
  obtain ⟨o⟩ := nonempty_finiteEtaleFiber_cover L (Polynomial.X : Polynomial L) (affineLineOrigin L)
  have : LocallyOfFiniteType (affineLineStructureMap L) := locallyOfFiniteType_specPolynomial L
  let j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)) := Nonempty.some IsCofiltered.nonempty
  let C' := C.precomp s baseEq
  have two : IsUnit (2 : Z) := by
    simpa only [map_ofNat] using ((Ring.two_ne_zero odd).isUnit.map (algebraMap k L)).map (algebraMap L (Z))
  let etz := (KummerSign.cover_finiteEtale _ (unit.map (z)) two).1
  let G := KummerSign.signSheaf ((z) u) etz (O)
  let U := (D ((z) b)) ⋙ tensorCoefficientRight G
  let T := (D t) ⋙ tensorCoefficientRight (KummerSign.signSheaf u₀ et₀ (O))
  let e := presentationPullback ι ψ L S r a w s φ fac T ≪≫
    signedOrderPhaseDiagram_pullback ι ψ L φ t ((z) b) ht odd u₀ ((z) u) hu et₀ etz
  let N := (liftMod S).obj (KummerSign.signSheaf u et (O))
  let l : (etaleModuleInverseImage.{0,0} (O) (i)).obj N ≅ (liftMod (Z)).obj G := by
    letI := (z).toRingHom.toAlgebra
    exact (liftedModuleInverseImage (O) (i)).app _ ≪≫ (liftMod (Z)).mapIso
      (KummerSign.signSheaf_baseChange u ((z) u) rfl et etz (O))
  let tw := Functor.isoWhiskerLeft (D ((z) b)) (liftedTensorCoefficientRight (O) G) ≪≫
    Functor.isoWhiskerLeft (Tz) ((curriedTensor _).flip.mapIso l.symm)
  let h := projectMultiplierAbsoluteTowerIso_sign ι ψ L B o j₀ odd nt Ω S v r a b d jx (EndpointOrthogonality.stacksCompactification C') u unit et
  let eq := Functor.isoWhiskerRight tw (multiplierCompactDegree (O) ((i) ≫ (g)) (EndpointOrthogonality.stacksCompactification C') d) ≪≫ h.symm
  exact (orderSystemRank_precomp ι ψ C s baseEq d _ _ e).trans
    ((orderSystemRank_eq_multiplierRank ι ψ C' d U).trans (multiplierCompactOrderRank_congr ι ψ _ _ _ _ _ _ _ _ eq))

end DimensionGrowth.BettiPhaseGraph
