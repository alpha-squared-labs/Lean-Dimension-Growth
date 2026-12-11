/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The uniform Betti problem may be proved on single geometric fibres.
Fixing a parameter preserves regularity and gives a complexity bound before
the residue field, character, phase or parameter is chosen. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth
namespace Phase
variable {K : Type} [Field K] {p n : ℕ}

private def fibreCoordinates (z : Vec K p) (m : ℕ) : Fin (p+m) → Poly K (0+m) :=
  Fin.append (C ∘ z) (fun i ↦ X (i.natAdd 0))

private theorem fibreCoordinates_degree (z : Vec K p) (m : ℕ) (i : Fin (p+m)) :
    (fibreCoordinates z m i).totalDegree ≤ 1 := by
  cases i using Fin.addCases <;> simp [fibreCoordinates]

private theorem fibreCoordinates_map (z : Vec K p) (m : ℕ) (x : Vec K (0+m)) :
    topTwistChartMap (fibreCoordinates z m) x = Fin.append z (back x) := by
  funext i
  cases i using Fin.addCases <;> simp [topTwistChartMap,fibreCoordinates,back]

private theorem regOn_polynomialPullback {a b : ℕ} (J : Fin a → Poly K b) {S : Set (Vec K a)}
    {v : Vec K a → K} (reg : regOn S v) : regOn (topTwistChartMap J ⁻¹' S) (v ∘ topTwistChartMap J) := by
  have ev (x : Vec K b) (P : Poly K a) : eval x (aeval J P) = eval (topTwistChartMap J x) P := by
    change aeval (R := K) x (aeval J P) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  intro x hx
  obtain ⟨g,h,unit,eq⟩ := reg _ hx
  exact ⟨aeval J g,aeval J h,(ev x h) ▸ unit,fun y hy nz ↦ by
    simpa only [ev,Function.comp_apply] using eq _ hy ((ev y h) ▸ nz)⟩

/-- Both phase graphs, the domain and local regular presentations can be
specialized at an arbitrary geometric parameter, with a uniform budget. -/
theorem geometricFibre_bounded {k : Type} [Field k] (A : Phase k p n) {b : ℕ}
    (size : A.bounded b) (z : Vec (Alg k) p) : (A.geometricFibre z).bounded (3*b+1) := by
  let J := fibreCoordinates z n
  let G := fibreCoordinates z (n+1)
  let W := joint A.domain
  let read (v : Vec (Alg k) p → Vec (Alg k) n → Alg k) (y : Vec (Alg k) (p+n)) := v (front y) (back y)
  have first (x : Vec (Alg k) (0+n)) : front (topTwistChartMap J x) = z := by
    rw [fibreCoordinates_map]; exact funext (Fin.append_left _ _)
  have last (x : Vec (Alg k) (0+n)) : back (topTwistChartMap J x) = back x := by
    rw [fibreCoordinates_map]; exact funext (Fin.append_right _ _)
  have coords (w : Vec (Alg k) ((0+n)+1)) :
      front (n := 1) (topTwistChartMap G w) = topTwistChartMap J (front w) ∧
      topTwistChartMap G w (Fin.last (p+n)) = w (Fin.last (0+n)) := by
    rw [fibreCoordinates_map,fibreCoordinates_map]
    constructor
    · funext i
      cases i using Fin.addCases with
      | left i => exact (Fin.append_left ..).trans (Fin.append_left ..).symm
      | right i => exact (Fin.append_right z (back (m := 0) (n := n+1) w) (i.castAdd 1)).trans (Fin.append_right z (back (m := 0) (n := n) (front (n := 1) w)) i).symm
    · exact Fin.append_right z _ (Fin.last n)
  have mask : topTwistChartMap J ⁻¹' W = joint (A.geometricFibre z).domain := Set.ext fun x ↦ by
    change back (topTwistChartMap J x) ∈ A.domain (front (topTwistChartMap J x)) ↔ back x ∈ A.domain z
    rw [first,last]
  have value (v) : read v ∘ topTwistChartMap J = fun x ↦ v z (back x) := by
    funext x; simp only [Function.comp_apply,read,first,last]
  have graph (v) : topTwistChartMap G ⁻¹' functionGraph W (read v) =
      functionGraph (joint (A.geometricFibre z).domain) (fun x ↦ v z (back x)) := by
    ext w
    change (front (n := 1) (topTwistChartMap G w) ∈ W ∧ topTwistChartMap G w (Fin.last (p+n)) =
      read v (front (n := 1) (topTwistChartMap G w))) ↔ _
    rw [(coords w).1,(coords w).2]
    change (front (n := 1) w ∈ topTwistChartMap J ⁻¹' W ∧ _ = (read v ∘ topTwistChartMap J) (front (n := 1) w)) ↔ _
    rw [mask,value]
    rfl
  have arity := size.1.1
  have gc (v) (c : complexity (functionGraph W (read v)) b) := (graph v) ▸
    (topTwistChart_preimageComplexity G (fibreCoordinates_degree z _) c).enlarge
      (show 0+(n+1)+b+b*1 ≤ 3*b+1 by omega)
  have reg (v) (r : regOn W (read v)) := mask ▸ value v ▸ regOn_polynomialPullback J r
  refine ⟨mask ▸ (topTwistChart_preimageComplexity J (fibreCoordinates_degree z _) size.1).enlarge
    (show 0+n+b+b*1 ≤ 3*b+1 by omega),gc A.value size.2.1,gc A.unit size.2.2.1,reg A.value size.2.2.2.1,
    reg A.unit size.2.2.2.2.1,?_⟩
  intro x hx
  have h : topTwistChartMap J x ∈ W := Set.ext_iff.mp mask x |>.mpr hx
  have nz := size.2.2.2.2.2 _ h
  change read A.unit (topTwistChartMap J x) ≠ 0 at nz
  change A.unit z (back x) ≠ 0
  rw [←congrFun (value A.unit) x]
  exact nz

end Phase

/-- A bound on the compact ranks of phases having no external parameters.
The geometric phase functions and Kummer unit may have arbitrary algebraic
coefficients. -/
def NullaryUniformBetti (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (n : ℕ) (A : Phase k 0 n)
    (ψ : AddChar k ℂ), p₀ < ringChar k → A.bounded b → ψ ≠ 1 →
      (∑ i ∈ Finset.range (2*n+1), H.rank A ψ 0 i) ≤ C ∧ ∀ i > 2*n, H.rank A ψ 0 i = 0

theorem uniformBetti_iff_nullary (H : EtaleData) (fibre : GeometricFibreRanks H) :
    Claim.uniformBetti H ↔ NullaryUniformBetti H := by
  constructor
  · intro all b
    obtain ⟨C,p,est⟩ := all b
    exact ⟨C,p,fun k _ _ n A ψ good size nt ↦ est k 0 n A ψ good size nt 0⟩
  · intro nullary b
    obtain ⟨C,p,est⟩ := nullary (3*b+1)
    refine ⟨C,p,?_⟩
    intro k _ _ r n A ψ good size nt z
    simp_rw [fibre k r n A ψ z]
    exact est k n (A.geometricFibre z) ψ good (A.geometricFibre_bounded size z) nt

/-- A source theorem may choose its bound and characteristic threshold
separately for each fixed ambient dimension and complexity. -/
@[expose] def FixedArityBetti (H : EtaleData) : Prop :=
  ∀ n b : ℕ, ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (A : Phase k 0 n)
    (ψ : AddChar k ℂ), p₀ < ringChar k → A.bounded b → ψ ≠ 1 →
      (∑ i ∈ Finset.range (2*n+1), H.rank A ψ 0 i) ≤ C ∧ ∀ i > 2*n, H.rank A ψ 0 i = 0

theorem uniformBetti_iff_fixedArity (H : EtaleData) (fibre : GeometricFibreRanks H) :
    Claim.uniformBetti H ↔ FixedArityBetti H := by
  rw [uniformBetti_iff_nullary H fibre]
  constructor
  · intro nullary n b
    obtain ⟨C,p,bound⟩ := nullary b
    exact ⟨C,p,fun k _ _ ↦ bound k n⟩
  · intro fixed b
    choose C p bound using fun n ↦ fixed n b
    let arities := Finset.range (b+1)
    refine ⟨arities.sup C,arities.sup p,?_⟩
    intro k _ _ n A ψ good size nt
    have arity := size.1.1
    have mem : n ∈ arities := Finset.mem_range.mpr (by omega)
    obtain ⟨total,high⟩ := bound n k A ψ ((Finset.le_sup mem).trans_lt good) size nt
    exact ⟨total.trans (Finset.le_sup mem),high⟩

end DimensionGrowth
