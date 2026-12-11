/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointReductionTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexRankCertificate

/-! The norm cost of preserving the original midpoint fibre at one
specified integral shift. Both the cubic coefficients and the shift
are bounded inputs to a single universal family. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The prime preserves all three tests at this individual shift,
in every algebraically closed realization of the residue field. -/
def preservesPolarShift (K : Type) [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (h : Vec (𝓞 K) n) (J : Ideal (𝓞 K)) : Prop :=
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : 𝓞 K →+* k), RingHom.ker ρ = J →
    polarShiftData (map ρ F) (ρ ∘ h) = polarShiftData (map g F) (g ∘ h)

/-- The norm exponent is chosen before the integral cubic and shift.
The exceptional divisor includes residue characteristic two. -/
theorem midpointShift_certificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ d : ℕ, ∀ T ≥ (2:ℝ), ∀ (F : Poly (𝓞 K) n) (h : Vec (𝓞 K) n),
      F.totalDegree ≤ 3 → (∀ v, integralWidth (F.coeff v:K) T) →
      (∀ i, integralWidth (h i:K) T) →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ T^d ∧
        ∀ J : Ideal (𝓞 K), z ∉ J → preservesPolarShift K F h J := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun j : E ↦ (X ((e j).castAdd n) : Poly ℤ (p+n)))
  let u (i : Fin n) : Poly ℤ (p+n) := X (i.natAdd p)
  obtain ⟨S,tests⟩ := midpointShift_reductionTests P u
  obtain ⟨d,cost⟩ := tests_normProduct K (insert 4 S)
  refine ⟨d,?_⟩
  intro T two F h deg wc wh
  let t := Fin.append (fun j : Fin p ↦ F.coeff (e.symm j).val) h
  let θ := (aeval t : Poly ℤ (p+n) →ₐ[ℤ] 𝓞 K).toRingHom
  have model : map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using affineFromCoefficients_recover F deg
  have point : θ ∘ u = h := by ext i; simp [θ,u,t]
  have widths (i : Fin (p+n)) : integralWidth (t i:K) T := by
    exact Fin.addCases (fun j ↦ by simpa only [t,Fin.append_left] using wc (e.symm j).val)
      (fun j ↦ by simpa only [t,Fin.append_right] using wh j) i
  obtain ⟨z,nz,sz,keep⟩ := cost T t two widths
  refine ⟨z,nz,sz,?_⟩
  intro J good k _ _ ρ ker
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have same (v) (hv : v∈insert 4 S) : (ρ.comp θ) v=0 ↔ (g.comp θ) v=0 := by
    change ρ (θ v)=0 ↔ g (θ v)=0
    rw [map_eq_zero_iff _ inj]
    change θ v ∈ RingHom.ker ρ ↔ θ v = 0
    rw [ker]
    exact keep J good v hv
  have four : (4:k) ≠ 0 := by
    have eq := same 4 (Finset.mem_insert_self ..)
    simp only [map_ofNat] at eq
    exact mt eq.mp (by norm_num)
  have result := tests k (Alg K) (ρ.comp θ) (g.comp θ) four (by norm_num)
    (fun v hv ↦ same v (Finset.mem_insert_of_mem hv))
  change polarShiftData (map ρ F) (ρ ∘ h) = polarShiftData (map g F) (g ∘ h)
  rw [←map_map,←map_map,model] at result
  simpa only [RingHom.coe_comp,Function.comp_assoc,point] using result

/-- Equality of the three tested quantities gives both directions of
membership in T, for every threshold b, on the original displacement. -/
theorem preservesPolarShift_exceptionalT {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly (𝓞 K) n} {h : Vec (𝓞 K) n} {J : Ideal (𝓞 K)} (kept : preservesPolarShift K F h J)
    {k : Type} [Field k] [IsAlgClosed k] (ρ : 𝓞 K →+* k) (ker : RingHom.ker ρ=J) (b : ℕ) :
    let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
    ρ ∘ h ∈ exceptionalT (map ρ F) b ↔ g ∘ h ∈ exceptionalT (map g F) b := by
  intro g
  have eq := kept k ρ ker
  exact and_congr (Iff.of_eq (congrArg Prod.fst eq))
    (Iff.of_eq (congrArg (fun d : Prop × ℕ × WithBot ℕ∞ ↦ ↑(b+3) ≤ d.2.2) eq))

end DimensionGrowth
