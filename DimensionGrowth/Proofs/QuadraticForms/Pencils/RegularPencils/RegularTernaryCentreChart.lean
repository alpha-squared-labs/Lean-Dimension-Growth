/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedChartCodimension
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreRanks

/-! The affine Fourier estimate on the original principal open of the
three normal variables, allowing arbitrary regular phases on that open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre
open EllipticArtinSchreier BettiPhaseGraph KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
variable (D : Poly (Alg k) 3)
local notation "S" => _root_.Localization.Away D
local notation "loc" => algebraMap (Poly K 3) (S)
local notation "coords" => fun i : Fin 3 ↦ (loc) (X i)

omit [Fintype k] in
private theorem coordinatePoints_injective :
    Function.Injective (fun a : (S) →ₐ[K] K ↦ a ∘ (coords)) := by
  intro a b h
  apply IsLocalization.algHom_ext (Submonoid.powers D)
  apply MvPolynomial.algHom_ext
  exact fun i ↦ congrFun h i

/-- Three coordinates retain the frequencies. A fourth records the base
phase as a regular function on the principal open. -/
private def graphTwists (r : S) : Twists k 0 (3+1) 3 where
  domain _ := Set.range (fun a : (S) →ₐ[K] K ↦ a ∘ Fin.append (coords) ![r])
  phase := X (((0 : Fin 1).natAdd 3).natAdd 0)
  outputs i := X ((i.castAdd 1).natAdd 0)

omit [Fintype k] in
private theorem graphOutput (r : S) (z : Vec K 0) (y : Vec K (3+1)) :
    (graphTwists D r).D z y = front y := by
  funext i
  simp only [Twists.D,graphTwists,geometric,map_X,eval_X,Fin.append_right,front]

omit [Fintype k] in
private theorem graph_finiteFibres (r : S) : (graphTwists D r).finiteFibres := by
  intro z w
  apply Set.Subsingleton.finite
  rintro _ ⟨⟨a,rfl⟩,ha⟩ _ ⟨⟨b,rfl⟩,hb⟩
  have eq := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  rw [graphOutput,graphOutput] at eq
  have read (a : (S) →ₐ[K] K) :
      front (a ∘ Fin.append (coords) ![r]) = a ∘ (coords) := by
    funext i
    simp [front]
  rw [read, read] at eq
  rw [coordinatePoints_injective D eq]

omit [Fintype k] in
private theorem graph_additivePhase (r : S) (w : Vec K 3) :
    aeval (Fin.append (coords) ![r]) ((graphTwists D r).phasePolynomial 0 w) =
      r + ∑ i, algebraMap K (S) (w i) * (loc) (X i) := by
  simp only [Twists.phasePolynomial,graphTwists,geometric,map_X,aeval_X,Fin.append_right,Fin.append_left,
    map_add,map_sum,map_mul,aeval_C,Matrix.cons_val_zero]

/-- On this very localization, the compact signed tower with any regular
base phase has the required codimension at each of the three frequencies.
The chosen compactification may vary with the frequency. -/
theorem principalOpen_signedRankCodimension [Nontrivial (S)] (r u : S) (hu : IsUnit u)
    (et : Algebra.Etale (S) (Cover u)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (C : Vec K 3 → TauCeti.Compactification (Spec.algebraMap K (S))) (i : ℕ) (high : 3 ≤ i) :
    codimAtLeast {w | compactTowerRank (C w).j
      (signedTower (k := k) (r + ∑ j, algebraMap K (S) (w j) * (loc) (X j)) u et) ι ψ i ≠ 0} (i-3) := by
  let x := Fin.append (coords) ![r]
  have inj : Function.Injective (fun a : (S) →ₐ[K] K ↦ a ∘ x) := by
    intro a b h
    apply coordinatePoints_injective D
    funext j
    simpa [x] using congrFun h (j.castAdd 1)
  have inside (a : (S) →ₐ[K] K) : a ∘ x ∈ (graphTwists D r).domain 0 := ⟨a,rfl⟩
  have dim : topologicalKrullDim (Spec (.of (S))) ≤ (3 : ℕ) := by
    apply (PrimeSpectrum.localization_comap_isInducing (S) (Submonoid.powers D)).topologicalKrullDim_le.trans
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
    simp
  simpa only [x,graph_additivePhase] using
    (graphTwists D r).chartOutput_signedRankCodimension ι ψ 0 x u et hu odd nt
      (graph_finiteFibres D r) inj inside C 3 i dim high

abbrev maskPolynomial (a d : K) : Poly K 3 := X 0 * (X 0 - C a) * (X 0 - C d)

omit [Fintype k] in
theorem maskPolynomial_ne_zero (a d : K) : maskPolynomial a d ≠ 0 := by
  have factor (z : K) : (X 0 - C z : Poly K 3) ≠ 0 := by
    intro h
    have test := congrArg (degreeOf (0 : Fin 3)) (sub_eq_zero.mp h)
    simp at test
  exact mul_ne_zero (mul_ne_zero (X_ne_zero _) (factor a)) (factor d)

variable (a d : Alg k)
local notation "R" => Localization.Away (maskPolynomial a d)
local notation "inc" => algebraMap (Poly K 3) (R)
local notation "t" => fun i : Fin 3 ↦ (inc) (X i)

omit [Fintype k] in
theorem firstCoordinate_isUnit : IsUnit ((t) 0) := by
  have h := IsLocalization.Away.algebraMap_isUnit («S» := R) (maskPolynomial a d)
  simp only [maskPolynomial,map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

omit [Fintype k] in
private theorem affinePoint_eval (g : (R) →ₐ[K] K) (P : Poly K 3) :
    g ((inc) P) = eval (g ∘ (t)) P := by
  have h : g.comp (Algebra.algHom K (Poly K 3) (R)) = aeval (g ∘ (t)) := by
    apply MvPolynomial.algHom_ext
    intro j
    exact (aeval_X («R» := K) (g ∘ (t)) j).symm
  exact (DFunLike.congr_fun h P).trans (by rw [aeval_eq_eval])

omit [Fintype k] in
/-- The chart coordinates recover the entire three-variable mask. -/
theorem gaussChart_points :
    Set.range (fun g : (R) →ₐ[K] K ↦ g ∘ (t)) =
      {z | z 0 * (z 0-a) * (z 0-d) ≠ 0} := by
  ext z
  constructor
  · rintro ⟨g,rfl⟩
    have nz := ((IsLocalization.Away.algebraMap_isUnit («S» := R) (maskPolynomial a d)).map g).ne_zero
    rw [affinePoint_eval] at nz
    simpa only [maskPolynomial,eval_mul,eval_sub,eval_C,eval_X,Set.mem_ofPred_eq] using nz
  · intro hz
    have nz : IsUnit (aeval z (maskPolynomial a d)) := isUnit_iff_ne_zero.mpr (by
      simpa only [aeval_eq_eval,maskPolynomial,eval_mul,eval_sub,eval_C,eval_X,Set.mem_ofPred_eq] using hz)
    let g := IsLocalization.Away.liftAlgHom («S» := R) (maskPolynomial a d) (f := aeval z) nz
    refine ⟨g,funext fun i ↦ ?_⟩
    change g ((inc) (X i)) = z i
    simp only [g,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    exact aeval_X z i

/-- On the original masked open the regular base phase, all three twists
and the unit agree pointwise with the `Claim.regularTernaryCentre` formula. Its signed tower has
the asserted codimension for every frequency-dependent compactification. -/
theorem gaussChart_signedRankCodimension {m : ℕ} (A : Mat K m) (b : Fin m → Poly K 3)
    (c : Poly K 3) (v : Vec K m) (σ : K) (hσ : σ ≠ 0) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    letI := Localization.Away.isDomain (maskPolynomial_ne_zero a d)
    ∃ (r u : R) (et : Algebra.Etale (R) (Cover u)), IsUnit u ∧
      (∀ (g : (R) →ₐ[K] K) (w : Vec K 3), g ∘ (t) ∈ (phase A b c v σ a d).domain w ∧
        g (r + ∑ j, algebraMap K (R) (w j) * (t) j) = (phase A b c v σ a d).value w (g ∘ (t)) ∧
        g u = (phase A b c v σ a d).unit w (g ∘ (t))) ∧
      ∀ (C : Vec K 3 → TauCeti.Compactification (Spec.algebraMap K (R))) (i : ℕ), 3 ≤ i →
        codimAtLeast {w | compactTowerRank (C w).j
          (signedTower (k := k) (r + ∑ j, algebraMap K (R) (w j) * (t) j) u et) ι ψ i ≠ 0} (i-3) := by
  let := Localization.Away.isDomain (maskPolynomial_ne_zero a d)
  let h : Fin m → (R) := fun i ↦ algebraMap K (R) σ * (inc) (b i) + algebraMap K (R) (v i)
  let q := ∑ i, h i * ∑ j, algebraMap K (R) (A i j) * h j
  let s := algebraMap K (R) σ * (t) 0
  have hs : IsUnit s := ((isUnit_iff_ne_zero.mpr hσ).map (algebraMap K (R))).mul (firstCoordinate_isUnit a d)
  let r := algebraMap K (R) σ * (inc) c - q * (↑hs.unit⁻¹ : R)
  let u := ((t) 0) ^ m
  have hu : IsUnit u := (firstCoordinate_isUnit a d).pow m
  have two : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k (R))
  let et := (KummerSign.cover_finiteEtale u hu two).1
  refine ⟨r,u,et,hu,?_,principalOpen_signedRankCodimension (maskPolynomial a d) r u hu et ι ψ odd nt⟩
  intro g w
  have nonzero := ((IsLocalization.Away.algebraMap_isUnit («S» := R) (maskPolynomial a d)).map g).ne_zero
  rw [affinePoint_eval] at nonzero
  have inv : g (↑hs.unit⁻¹ : R) = (g s)⁻¹ := by
    simpa only [IsUnit.unit_spec] using map_units_inv g hs.unit
  refine ⟨by simpa only [phase,maskPolynomial,Set.mem_ofPred_eq,eval_mul,eval_sub,eval_C,eval_X] using nonzero,?_,
    by simp only [u,phase,map_pow,Function.comp_apply]⟩
  have bc := affinePoint_eval a d g c
  have bb (j : Fin m) := affinePoint_eval a d g (b j)
  simp only [r,q,h,map_add,map_sub,map_sum,map_mul,g.commutes,bc,bb,inv,s,phase,quad,dot,
    Algebra.algebraMap_self_apply,
    Matrix.mulVec,dotProduct,Function.comp_apply,div_eq_mul_inv]
  ring

end DimensionGrowth.RegularTernaryCentre
