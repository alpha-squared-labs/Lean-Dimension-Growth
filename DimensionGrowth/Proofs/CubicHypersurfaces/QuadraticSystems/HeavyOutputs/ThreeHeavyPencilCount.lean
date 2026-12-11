/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourHeavyCount
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Summing the three-heavy hyperplane pencil against original
displacements. The local input counts distinct light quotient values
on one retained pencil member. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The two omitted pencil hyperplanes give a proper quadratic cut in
the original model, even if one of their sections is reducible. -/
theorem threeHeavy_chartTest {k : Type} [Field k] {G : Poly k 7} (geo : geoForm 3 G)
    (σ : Equiv.Perm (Fin 7)) (e : k) : ∃ E : Poly k 7, E.totalDegree ≤ 3 ∧ ¬geometric G ∣ geometric E ∧
      ∀ y : Vec k 7, eval y E ≠ 0 → y (σ 1) ≠ 0 ∧ y (σ 0)/y (σ 1) ≠ e := by
  let E : Poly k 7 := X (σ 1)*(X (σ 0)-C e*X (σ 1))
  have eq (y : Vec k 7) : eval y E = y (σ 1)*(y (σ 0)-e*y (σ 1)) := by simp [E]
  have hom : E.IsHomogeneous 2 := (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul e))
  have diff : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  let y (i : Fin 7) := if i = σ 0 then e+1 else (1:k)
  have nz : E ≠ 0 := fun zero ↦ (one_ne_zero : (1:k) ≠ 0) (by simpa [y,diff,zero] using (eq y).symm)
  let ι := algebraMap k (Alg k)
  have ne : geometric E ≠ 0 := fun z ↦ nz (MvPolynomial.map_injective ι ι.injective (z.trans (map_zero _).symm))
  refine ⟨E,hom.totalDegree_le.trans (by decide),?_,?_⟩
  · intro div
    have le := totalDegree_le_of_dvd_of_isDomain div ne
    have gd : (geometric G).totalDegree = 3 := (geo.1.map ι).totalDegree geo.2.ne_zero
    have ed : (geometric E).totalDegree = 2 := (hom.map ι).totalDegree ne
    omega
  intro y hy
  rw [eq] at hy
  have right := left_ne_zero_of_mul hy
  exact ⟨right,fun bad ↦ right_ne_zero_of_mul hy (sub_eq_zero.mpr ((div_eq_iff right).mp bad))⟩

def threeHeavyPlaneClasses {K : Type} [Field K] [NumberField K]
    (Z : Vec K 9 →ₗ[K] Vec K 4) (X : Set (Vec K 9)) (R η C : ℝ) (e : K) : Prop :=
  let U := integralBoxSpan (LinearMap.ker Z) (2^finrank ℚ K*R)
  ∀ t : K, t ≠ e → CardBound {y ∈ Z '' X | y 1 ≠ 0 ∧ y 0/y 1 = t}
    (C*R^(7-(finrank K U:ℝ)+η)*planeHeight U)

theorem threeHeavy_pencilCount (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K] :
    ∃ c > (0:ℝ), ∀ (G : Poly K 7) (L : Vec K 9 →ₗ[K] Vec K 7) (σ : Equiv.Perm (Fin 7)) (X S : Set (Vec K 9))
      (R η C : ℝ) (e : K), effective G = 7 → threeHeavyBinarySystem G σ → 1 ≤ R → 0 < C →
      X ⊆ integralBox K 9 R → S ⊆ X → threeHeavyPlaneClasses (threeHeavyBaseMap L σ) X R η C e →
      (∀ p ∈ S, (L p) (σ 1) ≠ 0 ∧ (L p) (σ 0)/(L p) (σ 1) ≠ e ∧
        1 ≤ finrank K (fibreDifferenceSpan (L '' X) (L p) (fun i : Fin 4 ↦ σ (i.castAdd 3))
          (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i))) ∧ sortedFibreIsKernel (m := 4) (h := 3) G (L '' X) (L p) σ) →
      CardBound S ((c*C)*R^(7+η)) := by
  classical
  obtain ⟨D,hD,displacements⟩ := shortSubspaceBox_count lattice K 9
  let m := (2:ℝ)^finrank ℚ K
  have mu : 1 ≤ m := one_le_pow₀ (by norm_num)
  have mp := zero_lt_one.trans_le mu
  have dp := zero_lt_one.trans_le hD
  refine ⟨4*D*m^9,by positivity,?_⟩
  intro G L σ X S R η C e rank binary hR hC box sub planes points
  let Z := threeHeavyBaseMap L σ
  let T := threeHeavyTopMap L σ
  let U := integralBoxSpan (LinearMap.ker Z) (m*R)
  let a := finrank K U
  let J := planeHeight U
  let H := {h ∈ ((LinearMap.ker Z : Submodule K _) : Set _) ∩ integralBox K 9 (m*R) | T h ≠ 0}
  let V := C*R^(7-(a:ℝ)+η)*J
  have rp := zero_lt_one.trans_le hR
  have jp : 0 < J := Height.mulHeight_pos _
  have vp : 0 < V := by dsimp only [V]; positivity
  have num := (displacements (LinearMap.ker Z) (m*R) (one_le_mul_of_one_le_of_one_le mu hR)).subset
    (S := H) (fun _ h ↦ h.1)
  let directions (h : Vec K 9) : Finset K := if ok : T h ≠ 0 then
    (threeHeavy_displacementDirections rank σ binary (T h) ok).choose else ∅
  have two {h} (hh : h ∈ H) : (directions h).card ≤ 2 ∧ ∀ p : Vec K 9, Z p 1 ≠ 0 →
      eval (L p) (fibrePolarMap G (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i)) (T h)) = 0 →
      Z p 0/Z p 1 ∈ directions h := by
    obtain ⟨bound,hit⟩ := (threeHeavy_displacementDirections rank σ binary (T h) hh.2).choose_spec
    simp only [directions,dite_eq_left hh.2]
    exact ⟨bound,fun p ↦ hit (L p)⟩
  let Y (h : Vec K 9) := {y ∈ Z '' X | y 1 ≠ 0 ∧ y 0/y 1 ≠ e ∧ y 0/y 1 ∈ directions h}
  have bw (h) (hh : h ∈ H) : CardBound (Y h) (2*V) := by
    let indices := (directions h).erase e
    have size : CardBound (indices : Set K) 2 := ⟨indices.finite_toSet,by
      rw [Set.ncard_coe_finset]
      exact_mod_cast ((directions h).card_erase_le.trans (two hh).1)⟩
    refine cardBound_of_set_cover size (Y h) (fun t ↦ {y ∈ Z '' X | y 1 ≠ 0 ∧ y 0/y 1 = t.val}) ?_ vp.le ?_
    · rintro y ⟨inX,nonzero,away,hit⟩
      exact ⟨⟨_,Finset.mem_erase.mpr ⟨away,hit⟩⟩,inX,nonzero,rfl⟩
    · intro t
      exact planes t.val (Finset.mem_erase.mp t.property).1
  have total := countTaggedFibres (m := 2) (S := S) Z Y num (by positivity : 0 ≤ 2*V) bw (by
    rintro ⟨_,p,hp,rfl⟩
    obtain ⟨nonzero,away,big,full⟩ := points p hp
    obtain ⟨tag,f,inj,fit⟩ := threeHeavy_shortDisplacements G L σ X p R rp.le box (sub hp) big full
    refine ⟨tag,f,inj,?_⟩
    intro x hx same
    obtain ⟨ker,short,nh,on⟩ := fit x (sub hx) same
    have fh : f x ∈ H := ⟨⟨ker,short⟩,nh⟩
    exact ⟨fh,⟨p,sub hp,rfl⟩,nonzero,away,(two fh).2 p nonzero on⟩)
  have dim : a ≤ 9 := (Submodule.finrank_le U).trans_eq (finrank_fin_fun K)
  have exponent : R^a*R^(7-(a:ℝ)+η) = R^(7+η) := by
    rw [← Real.rpow_natCast,← Real.rpow_add rp]; congr 1; ring
  apply total.weaken
  change 2*(D*(m*R)^a/J*(2*V)) ≤ ((4*D*m^9)*C)*R^(7+η)
  calc
    _ = ((4*D*m^a)*C)*(R^a*R^(7-(a:ℝ)+η)) := by dsimp only [V]; rw [mul_pow]; field_simp; ring
    _ ≤ _ := by rw [exponent]; gcongr

end DimensionGrowth
