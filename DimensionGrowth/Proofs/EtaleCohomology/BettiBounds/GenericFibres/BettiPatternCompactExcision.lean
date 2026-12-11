/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTestLocalization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricFirstReduction

/-! Iterated compact-support excision for finite open tests on the source.
Every rank is taken after inverse limit and character specialization. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "Sh" => ModSheaf X R

/-- The coefficient functor for one complete sequence of test outcomes,
in the given order. -/
@[expose] def patternCut : {m : ℕ} → (Fin m → X.Opens) → (Fin m → Bool) → (Sh ⥤ Sh) → (Sh ⥤ Sh)
  | 0, _, _, L => L
  | _+1, U, v, L => patternCut (Fin.tail U) (Fin.tail v) (L ⋙ testPiece (U 0) (v 0))

variable {k : Type} [Field k] [Fintype k] {K : Type} [Field K] [algClosed : IsAlgClosed K]
    {f : X ⟶ Spec (.of K)} [sep : IsSeparated f] [ft : LocallyOfFiniteType f] [qc : QuasiCompact f]
local notation "Λ" => Integral k
variable (C : TauCeti.Compactification f)
variable (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k))

/-- The module at one degree of a cut tower on the chosen compactification. -/
@[expose] def cutCompactModule (C : TauCeti.Compactification f) (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k)) (L : ModSheaf X (Integral k) ⥤ ModSheaf X (Integral k)) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : ModuleCat.{0} Coeff :=
  (ModuleCat.extendScalars (specialize k ι ψ)).obj (limit ((D ⋙ L) ⋙ fourierCompactModuleFunctor C.j (Λ) d))

variable (lc : ∀ i : ℕᵒᵖ, (D.obj i).IsLocallyConstantIn X.smallEtaleTopology (fun E : ModuleCat.{0} (Integral k) ↦ Finite E))
    (ann : ∀ i : ℕᵒᵖ, 2^i.unop • 𝟙 (D.obj i) = 0)

include lc ann algClosed sep ft qc

theorem cutCompactModule_finite (L : ModSheaf X (Integral k) ⥤ ModSheaf X (Integral k)) [L.Additive] (cut : FourierFiniteCut L)
    (reg : RegularOrZeroStalks (D ⋙ L)) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Module.Finite Coeff (cutCompactModule C D L d ι ψ) := by
  have : (extensionByZero C.j (Λ)).Additive := (extensionByZeroAdjunction C.j).left_adjoint_additive
  exact (regularStalks_cohomology_finite ((D ⋙ L) ⋙ extensionByZero C.j (Λ)) (regularOrZero_extension _ C.j reg)
    (fun i ↦ coefficientAnnihilator_map (L ⋙ extensionByZero C.j (Λ)) (ann i)) d
    (fun i ↦ compactFinite_of_finiteCut C L cut (D.obj i) (lc i) 2 i.unop (ann i) d) ι ψ).2

private theorem sourceExcision (L : ModSheaf X (Integral k) ⥤ ModSheaf X (Integral k)) [L.Additive] (cut : FourierFiniteCut L)
    (reg : RegularOrZeroStalks (D ⋙ L)) (U : X.Opens) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    finrank Coeff (cutCompactModule C D L d ι ψ) ≤
      finrank Coeff (cutCompactModule C D (L ⋙ testPiece U true) d ι ψ) +
      finrank Coeff (cutCompactModule C D (L ⋙ testPiece U false) d ι ψ) := by
  let H := fourierCompactModuleFunctor C.j (Λ) d
  let G := D ⋙ L
  let u := Functor.whiskerRight (Functor.whiskerLeft G (extensionByZeroAdjunction (R := Λ) U.ι).counit) H
  let v := Functor.whiskerRight (Functor.whiskerLeft G (openBoundaryQuotient (R := Λ) U)) H
  have z : u ≫ v = 0 := by
    apply NatTrans.ext
    funext i
    let A := openLocalization U.ι (G.obj i)
    change H.map A.f ≫ H.map A.g = 0
    rw [← H.map_comp,A.zero,H.map_zero]
  let Z := ShortComplex.mk u v z
  have : (extensionByZero C.j (Λ)).Additive := (extensionByZeroAdjunction C.j).left_adjoint_additive
  have ex (i : ℕᵒᵖ) : (Z.map ((evaluation _ _).obj i)).Exact := by
    let A := openLocalization U.ι (G.obj i)
    have seq := Deligne.smallExtensionByZero_shortExact C.j (Λ) A (openLocalization_shortExact U.ι _)
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    exact Sheaf.H.longSequence_exact₂ (shortExact_underlyingAbelian _ seq) y hy
  obtain ⟨ro,rc⟩ := regularOrZero_localization G reg U
  have : ∀ i, Finite (Z.X₁.obj i) := fun i ↦ compactFinite_of_finiteCut C (L ⋙ testPiece U true)
    (finiteCut_testPiece cut U true) (D.obj i) (lc i) 2 i.unop (ann i) d
  exact (specializedExcision_finrank Z ex ι ψ
    (cutCompactModule_finite C D lc ann _ (finiteCut_testPiece cut U true) ro d ι ψ)
    (cutCompactModule_finite C D lc ann _ (finiteCut_testPiece cut U false) rc d ι ψ)).2

/-- For any ordered family of m tests the compact rank is bounded by the
sum of the 2^m compact ranks of the actual localized diagrams. -/
theorem patternCompactRank_le_sum {m : ℕ} (U : Fin m → X.Opens) (L : ModSheaf X (Integral k) ⥤ ModSheaf X (Integral k)) [L.Additive]
    (cut : FourierFiniteCut L) (reg : RegularOrZeroStalks (D ⋙ L))
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    finrank Coeff (cutCompactModule C D L d ι ψ) ≤
      ∑ v : Fin m → Bool, finrank Coeff (cutCompactModule C D (patternCut U v L) d ι ψ) := by
  classical
  induction m generalizing L with
  | zero => simp [patternCut]
  | succ m ih =>
    let O := U 0
    let r (v : Fin (m+1) → Bool) := finrank Coeff (cutCompactModule C D (patternCut U v L) d ι ψ)
    let e := Fin.consEquiv (fun _ : Fin (m+1) ↦ Bool)
    change _ ≤ ∑ v, r v
    rw [← e.sum_comp r, Fintype.sum_prod_type, Fintype.sum_bool]
    have split := regularOrZero_localization (D ⋙ L) reg O
    have branch (b : Bool) (h : RegularOrZeroStalks (D ⋙ (L ⋙ testPiece O b))) :
        finrank Coeff (cutCompactModule C D (L ⋙ testPiece O b) d ι ψ) ≤
          ∑ w : Fin m → Bool, r (e (b,w)) := by
      apply (ih (Fin.tail U) (L ⋙ testPiece O b) (finiteCut_testPiece cut O b) h).trans_eq
      apply Finset.sum_congr rfl
      intro w _
      apply congrArg (fun A ↦ finrank Coeff (cutCompactModule C D A d ι ψ))
      change patternCut (Fin.tail U) w (L ⋙ testPiece O b) =
        patternCut (Fin.tail U) (Fin.tail (e (b,w))) (L ⋙ testPiece O (e (b,w) 0))
      have tailEq : Fin.tail (e (b,w)) = w := Fin.tail_cons (α := fun _ : Fin (m+1) ↦ Bool) b w
      have headEq : e (b,w) 0 = b := Fin.cons_zero (α := fun _ : Fin (m+1) ↦ Bool) b w
      rw [tailEq,headEq]
    exact (sourceExcision C D lc ann L cut reg O d ι ψ).trans (Nat.add_le_add (branch true split.1) (branch false split.2))

end DimensionGrowth.BettiPhaseGraph
