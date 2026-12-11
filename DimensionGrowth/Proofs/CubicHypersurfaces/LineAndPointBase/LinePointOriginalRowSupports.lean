/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalDimensions
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointGeometricLayers
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseEndpointRemainder
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixNonopposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Normal and Fourier supports for all original `Claim.lineAndIsolatedPoints` nonopposite rows.
The threefold zero-output exception can use the full zero-level locus
at cost f+2. The fourfold base still uses the external rays at cost f+3. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [Fintype k] {n f : ℕ}

def originalCut : Fin 8 → ℕ := ![2,4,5,6,6,6,7,8]

def originalRow (f : ℕ) (i : Fin 8) : ℝ × ℕ :=
  ((f:ℝ)-2+originalCut i/2,(![0,f-4,f-1,f+2,f-1+3,f+3,f+6,f+8] : Fin 8 → ℕ) i)

theorem originalRow_fifth_of_four (f : ℕ) (four : 4≤f) (six : f≤6) (i : Fin 8) :
    6*(originalRow f i).1-(originalRow f i).2≤5*((f+4:ℕ):ℝ)-16 := by
  interval_cases f <;> fin_cases i <;> norm_num [originalRow,originalCut]

theorem originalRow_fifth (f : ℕ) (five : 5≤f) (six : f≤6) (i : Fin 8) :
    6*(originalRow f i).1-(originalRow f i).2≤5*((f+4:ℕ):ℝ)-16 :=
  originalRow_fifth_of_four f (by omega) six i

def originalSupports (H : EtaleData) (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4) (ψ : AddChar k ℂ)
    (Q : Vec (Alg k) (n+n) →ₗ[Alg k] Vec (Alg k) (4+f)) : Fin 8 → Set (Vec (Alg k) (n+n)) :=
  let L := normalPair_twistFrame E.frame
  ![Set.univ,Q ⁻¹' largerPairs M E.normalOpen 1,Q ⁻¹' largerPairs M E.normalOpen 2,Q ⁻¹' endpointZeroParameters M,
    L ⁻¹' geometricDegreeSupport H M E ψ 3 6,Q ⁻¹' largerPairs M E.normalOpen 3,
    L ⁻¹' geometricDegreeSupport H M E ψ 4 7,L ⁻¹' geometricDegreeSupport H M E ψ 4 8]

theorem originalSupports_bounded_of_small (H : EtaleData) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (rows : Claim.fourNormalRows) (n f a : ℕ) (four : 4≤f) :
    ∃ b p₀,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],p₀<ringChar k →
      ∀ (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4),M.genericallyFinite → (∀ y≠0,affineDim (M.fiber y)≤1) →
      ∀ U : Submodule (Alg k) (Vec (Alg k) 4),finrank (Alg k) U=2 → linearPoints U⊆M.base →
      (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty → (∀ x∈E.normalOpen,x∉U) →
      complexity E.openSet a → complexity E.normalOpen a → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∀ (Q : Vec (Alg k) (n+n) →ₗ[Alg k] Vec (Alg k) (4+f)),Function.Surjective Q →
      ∀ i,complexity (originalSupports H M E ψ Q i) b ∧ codimAtLeast (originalSupports H M E ψ Q i) (originalRow f i).2 := by
  obtain ⟨b,p,layers⟩ := geometricFourierLayers_of_small H fourier fibre rows n f a four
  obtain ⟨b₁,s₁⟩ := largerPairs_complexity f a 1
  obtain ⟨b₂,s₂⟩ := largerPairs_complexity f a 2
  obtain ⟨b₃,s₃⟩ := largerPairs_complexity f a 3
  obtain ⟨b₀,s₀⟩ := endpointZeroParameters_complexity 4 f
  let B := (n+n+1)+b+b₁+b₂+b₃+b₀
  refine ⟨B,p,?_⟩
  intro k _ _ _ high M E gen levels U two line fin pts off orig mask ψ nt Q sur i
  let K := Alg k
  let L := normalPair_twistFrame E.frame
  have g := layers k high M E gen levels U two line fin pts off orig ψ nt
  have cod := ordinaryGeometry_of_small rows M four levels gen U fin E.normalOpen off
  have four := fourfoldGeometry_of_small M levels U two line fin E.normalOpen off
  have pull (d j t : ℕ) (cx : complexity (largerPairs M E.normalOpen d) t) (small : (n+n)+t≤B)
      (codim : codimAtLeast {z : Vec K (4+f) | ((d+1:ℕ):WithBot ℕ∞)≤affineDim (pairedDomain M E.normalOpen (front z) (back z))} j) :
      complexity (Q ⁻¹' largerPairs M E.normalOpen d) B ∧ codimAtLeast (Q ⁻¹' largerPairs M E.normalOpen d) j :=
    ⟨(complexity_linearPullback Q cx).enlarge small,codimAtLeast_surjectivePreimage Q sur
      (codim_subset (fun z h ↦ affineDim_ge_succ_of_not_dimAtMost (a:=d) (pairedDomain M E.normalOpen (front z) (back z)) h) codim le_rfl)⟩
  have twist (e : Fin 5) (r : ℕ) := And.intro
    ((complexity_linearPullback L.toLinearMap (g e r).1).enlarge (by dsimp [B];omega : (n+n)+b≤B))
    (codimAtLeast_surjectivePreimage L.toLinearMap L.surjective (g e r).2)
  fin_cases i
  · let c : Chart K (n+n) := ⟨[],[]⟩
    exact ⟨⟨by dsimp [B];omega,[c],by simp [B];omega,by simp [c,Chart.bounded],by simp [c,Chart.carrier,originalSupports]⟩,
      Or.inr ⟨by simp [originalRow],by simp [originalRow,originalSupports,affineDim_univ]⟩⟩
  · exact pull 1 _ _ (s₁ K M _ mask) (by dsimp [B];omega) cod.1
  · exact pull 2 _ _ (s₂ K M _ mask) (by dsimp [B];omega) cod.2
  · have bound := zeroFrequencyBase_codim M 2 (zeroLevel M U two fin)
    rw [show 4+f-2=f+2 by omega] at bound
    exact ⟨(complexity_linearPullback Q (s₀ K M)).enlarge (by dsimp [B];omega),codimAtLeast_surjectivePreimage Q sur bound⟩
  · exact twist 3 6
  · exact pull 3 _ _ (s₃ K M _ mask) (by dsimp [B];omega) four.2.1
  · exact twist 4 7
  · exact twist 4 8

/-- Uniform supports in the five- and six-output line-plus-points models. -/
theorem originalSupports_bounded (H : EtaleData) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (rows : Claim.fourNormalRows) (n f a : ℕ) (five : 5≤f) :
    ∃ b p₀,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],p₀<ringChar k →
      ∀ (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4),M.genericallyFinite →
      ∀ U : Submodule (Alg k) (Vec (Alg k) 4),finrank (Alg k) U=2 → linearPoints U⊆M.base →
      (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty → (∀ x∈E.normalOpen,x∉U) →
      complexity E.openSet a → complexity E.normalOpen a → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∀ (Q : Vec (Alg k) (n+n) →ₗ[Alg k] Vec (Alg k) (4+f)),Function.Surjective Q →
      ∀ i,complexity (originalSupports H M E ψ Q i) b ∧ codimAtLeast (originalSupports H M E ψ Q i) (originalRow f i).2 := by
  obtain ⟨B,p,estimate⟩ := originalSupports_bounded_of_small H fourier fibre rows n f a (by omega)
  refine ⟨B,p,?_⟩
  intro k _ _ _ high M E gen U two line finite pts
  exact estimate k high M E gen (smallFibres M five ⟨U,two,line,finite,pts⟩) U two line finite pts

end DimensionGrowth.LinePoint
