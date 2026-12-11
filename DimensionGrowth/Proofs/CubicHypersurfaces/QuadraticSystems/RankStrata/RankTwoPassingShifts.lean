/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoDisplacementCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarShiftLattice
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Transport of the rank-two alternative in the polar pencil estimates in singular codimension four to every
small-prime lattice and to each specialization passing its tests. -/

public noncomputable section
open Matrix MvPolynomial NumberField
namespace DimensionGrowth

/-- The two tests defining R agree before and after every passing
specialization, including their formulation over the original field. -/
theorem preservesPolarShift_rankTwo {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly (𝓞 K) n} {h : Vec (𝓞 K) n} {J : Ideal (𝓞 K)} (kept : preservesPolarShift K F h J)
    {k : Type} [Field k] [IsAlgClosed k] (ρ : 𝓞 K →+* k) (ker : RingHom.ker ρ=J) :
    let f := map (algebraMap (𝓞 K) K) F
    let u := fun i ↦ (h i:K)
    eval (ρ ∘ h) (map ρ F)=0 ∧ (hessian (map ρ F) (ρ ∘ h)).rank≤2 ↔
      eval u f=0 ∧ (hessian f u).rank≤2 := by
  intro f u
  let φ := algebraMap K (Alg K)
  have tests := kept k ρ ker
  have van := Iff.of_eq (congrArg Prod.fst tests)
  have rank := congrArg (fun d : Prop × ℕ × WithBot ℕ∞ ↦ d.2.1) tests
  change eval (ρ ∘ h) (map ρ F)=0 ↔ eval (φ ∘ u) (map (φ.comp (algebraMap (𝓞 K) K)) F)=0 at van
  change (hessian (map ρ F) (ρ ∘ h)).rank=(hessian (map (φ.comp (algebraMap (𝓞 K) K)) F) (φ ∘ u)).rank at rank
  rw [←MvPolynomial.map_map,←MvPolynomial.map_eval φ u,map_eq_zero_iff _ φ.injective] at van
  rw [←MvPolynomial.map_map,hessianRank_fieldMap φ] at rank
  exact and_congr van (Iff.of_eq (congrArg (·≤2) rank))

/-- If the original zeros have not already been paid, the passing
rank-two displacements satisfy the fourth-row count simultaneously
for every small prime and every residue realization of a large prime. -/
theorem rankTwo_passingShifts (lattice : Claim.latticeMinima) (pair : Claim.twoShortDirections)
    (boxes : Claim.boxesAndGrid) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (A η : ℝ) (ao : 1≤A) (loss : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly (𝓞 K) n) (B : ℝ), let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → singularCodim f 4 → 2≤B → shortFree f (A*B) → largeCoefficients f (A*B^(19/25:ℝ)) →
      CardBound (zeroBox f B) (C*B^((n:ℝ)-2+η)) ∨
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ (J : Ideal (𝓞 K)),
        ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : 𝓞 K →+* k), RingHom.ker ρ=J →
        CardBound {h ∈ shiftPool (K:=K) n I B | preservesPolarShift K F h J ∧
          eval (ρ ∘ h) (map ρ F)=0 ∧ (hessian (map ρ F) (ρ ∘ h)).rank≤2} (C*(B^(1/5:ℝ))^(n-5)) := by
  obtain ⟨M,mo,transfer⟩ := shiftPool_coneTransfer K
  obtain ⟨C,cp,count⟩ := originalRankTwo_scaled lattice pair boxes K n hn A M η ao mo loss
  refine ⟨C,cp,?_⟩
  intro F B f geo cod two free coeff
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have width := height_of_integralWidth (fun i : f.support ↦ f.coeff i.val)
    (one_le_mul_of_one_le_of_one_le ao (Real.one_le_rpow bo (by norm_num : (0:ℝ)≤19/25))) (fun i ↦ coeff i.val i.property)
  have wide : coeffHeight f ≤ A*B^A := width.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le bo (by linarith : (19/25:ℝ)≤A)) (zero_le_one.trans ao))
  have short : shortFree f B := fun x hx ↦ free x ⟨hx.1,hx.2.1,
    fun i v ↦ (hx.2.2 i v).trans (le_mul_of_one_le_left bp.le ao)⟩
  rcases count f B geo cod two short wide with bounded | direct
  · right
    intro I small J k _ _ ρ ker
    let R := {u : Vec K n | eval u f=0 ∧ (hessian f u).rank≤2}
    have cone (s : K) (ns : s≠0) (x : Vec K n) (hx : x∈R) : s • x∈R := by
      refine ⟨by rw [geo.1.eval_smul,hx.1,mul_zero],?_⟩
      rw [←cubicHessianMap_apply geo.1,map_smul,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ns),
        cubicHessianMap_apply geo.1]
      exact hx.2
    apply (transfer n B bo I small R _ cone bounded).subset
    rintro h ⟨pool,kept,van,low⟩
    exact ⟨pool,(preservesPolarShift_rankTwo kept ρ ker).mp ⟨van,low⟩⟩
  · exact Or.inl direct

end DimensionGrowth
