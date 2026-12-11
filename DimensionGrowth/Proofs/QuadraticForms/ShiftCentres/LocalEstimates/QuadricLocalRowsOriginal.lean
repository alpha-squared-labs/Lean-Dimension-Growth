/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! The nonopposite estimate on the original displacement and frequency
coordinates. Only the estimate on the vertex-free cubic is an input.
The same descended hyperplane and both endpoint restrictions enter the sum. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricLocalRows_original_marked (rows : Claim.quadricLocalRows) (n s : ℕ) (large : 10 ≤ s) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0 ≤ C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      p₀ < ringChar k → geoForm 3 F → effective F=s →
      singularCodim F 3 → quadricSpan F → ∀ (H : Submodule k (Vec k n)),
      positiveBinaryFlag (geometric F) (baseSpace H) →
      (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) →
      ∃ (G : Poly k s) (L : Vec k n →ₗ[k] Vec k s) (H₀ : Submodule k (Vec k s)),
        Function.Surjective L ∧ F = linearPullback L G ∧ H = H₀.comap L ∧ effective G = s ∧
        positiveBinaryFlag (geometric G) (baseSpace H₀) ∧
        ∀ (A S₀ : Submodule (Alg k) (Vec (Alg k) s)) (R : ℕ), normalFlag (geometric G) A S₀ (baseSpace H₀) R →
        Module.finrank (Alg k) S₀ + 3 = s → 3 ≤ R →
        (∃ d ∈ S₀, ∃ x ∈ baseSpace H₀, eval x (polar (geometric G) d) ≠ 0) →
        ∀ pair : Option (SplitQuadricEndpointPair (geometric G) A S₀ (baseSpace H₀) R),
        let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
        let O := P ⁻¹' quadricMarkedEndpointOpen (geometric G) A S₀ (baseSpace H₀) R pair
        admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
          fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
            then 0 else scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r) ≠ 0) (front z) (back z)) C b := by
  classical
  obtain ⟨C,b,p,onQuotient⟩ := rows s large
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback s n b
  let budget := max (n+b) d
  refine ⟨max 0 C,budget,max p 3,le_max_left ..,?_⟩
  intro k _ _ F char geo eff cod span H pos components
  have three : 3 < ringChar k := (le_max_right ..).trans_lt char
  have high := three.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (i : ℕ) (lo : 0 < i) (hi : i ≤ 3) : (i : Alg k) ≠ 0 := fun zero ↦
    (hi.trans_lt high).not_ge (Nat.le_of_dvd lo ((ringChar.spec (Alg k) i).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨G,L,J,split,eq,full,geoG⟩ := residueCubic_effectiveQuotient three geo eff
  have onto : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
  let H₀ := H.map L
  obtain ⟨saturated,posG⟩ := positiveFlag_originalHyperplaneQuotient L onto eq geo.1 cod H pos
  change H=H₀.comap L at saturated
  have transfer := geometricPositiveFlag_surjectiveQuotient L onto eq geo.1 cod H₀
  have maxG := transfer.2.2.mp (saturated ▸ components)
  refine ⟨G,L,H₀,onto,eq,saturated,full,posG,?_⟩
  intro A S₀ R flag width rk active pair
  let O := quadricMarkedEndpointOpen (geometric G) A S₀ (baseSpace H₀) R pair
  obtain ⟨adm,forCharacter⟩ := onQuotient k G ((le_max_left ..).trans_lt char) geoG full
    ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod)
    ((quadricSpan_surjectiveQuotient_of_pullback L onto eq).mp span) H₀ A S₀ R flag width rk active maxG pair
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have originalH : baseSpace H=(baseSpace H₀).comap P :=
    (congrArg baseSpace saturated).trans (baseSpace_quotientComap L onto H₀)
  have openUp := admissibleOpen_quotientPreimage L adm (geometricQuotient_surjective L onto)
  obtain ⟨complex,V,marked,len,proper,mask,stable⟩ := openUp
  refine ⟨⟨complex.enlarge (le_max_left ..),V,originalH ▸ marked,
    len.trans (le_max_left ..),proper,mask,stable⟩,?_⟩
  intro ψ nontriv
  have table := forCharacter ψ nontriv
  let S := {x : Vec k s | geomGrid O x}
  let E := {h : Vec k s | geomGrid (sectionVertex (geometric G) (baseSpace H₀)) h}
  let keep := fun (_ _ : Vec k s) (a r : k) ↦ a*r*(a+r) ≠ 0
  have bound := lift k L onto ψ nontriv G S E keep (max 0 C) (le_max_left ..)
    (table.monoConstant (le_max_right ..))
  have maskEq : {x : Vec k n | geomGrid (P ⁻¹' O) x}=L ⁻¹' S := by
    ext x
    change P (extendVec (algebraMap k (Alg k)) x) ∈ O ↔ extendVec (algebraMap k (Alg k)) (L x) ∈ O
    rw [show P (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec L x]
  have vertexEq (h : Vec k n) : geomGrid (sectionVertex (geometric F) (baseSpace H)) h ↔ L h ∈ E := by
    rw [saturated]
    exact geomGrid_sectionVertex_surjectiveQuotient L onto eq H₀ h
  have id : (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
          then 0 else scalarPiece ψ F {x | geomGrid (P ⁻¹' O) x} (fun _ _ a r ↦ a*r*(a+r) ≠ 0) (front z) (back z)) =
      (fun z ↦ if L (front z) ∈ E then 0 else scalarPiece ψ (linearPullback L G) (L ⁻¹' S)
        (fun h x ↦ keep (L h) (L x)) (front z) (back z)) := by
    funext z
    rw [if_congr (vertexEq (front z)) rfl rfl,maskEq,eq]
  rw [id]
  exact bound.enlarge (le_max_right ..)

/-- Selecting the single residue orbit gives an admissible open for the
original-box estimate at the chosen prime. -/
theorem quadricLocalRows_original (rows : Claim.quadricLocalRows) (n s : ℕ) (large : 10 ≤ s) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0 ≤ C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      p₀ < ringChar k → geoForm 3 F → effective F=s →
      singularCodim F 3 → quadricSpan F → ∀ (H : Submodule k (Vec k n)),
      positiveBinaryFlag (geometric F) (baseSpace H) →
      (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) →
      ∃ O : Set (Vec (Alg k) n), admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
        fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
          then 0 else scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r) ≠ 0) (front z) (back z)) C b := by
  obtain ⟨C,b,p,nc,rowsAt⟩ := quadricLocalRows_original_marked rows n s large
  refine ⟨C,b,p,nc,?_⟩
  intro k _ _ F char geo eff cod span H pos components
  obtain ⟨G,L,H₀,_,_,_,_,posG,table⟩ := rowsAt k F char geo eff cod span H pos components
  obtain ⟨A,S₀,R,flag,width,rk,active⟩ := posG
  exact ⟨_,table A S₀ R flag width rk active none⟩

end DimensionGrowth
