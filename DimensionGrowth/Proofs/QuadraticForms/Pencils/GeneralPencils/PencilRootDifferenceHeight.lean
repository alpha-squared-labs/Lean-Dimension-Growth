/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootPolar
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootHeightBudget
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilActivePolarHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricTransverseFlag

/-! The height of the actual second radical in the regular quotient count in eight effective variables. Both
normal directions and all three auxiliary spaces lie in the original
number field. The bound has precisely the exponent needed to count
the occupied singletons in the quotient. -/

public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

theorem pencilSecondRadical_height (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c≥(1:ℝ), ∀ (F : Poly K n) (S : Submodule K (Vec K n)) (P : PencilRootCoordinates S),
      geoForm 3 F → (∀ x∈S, eval x F=0) →
      let R := P.firstRadical F
      let E := P.secondRadical F
      finrank K R-finrank K E=1 →
      planeHeight E^2*planeHeight P.hyperplane≤c*coeffHeight F*planeHeight R^2 := by
  obtain ⟨c,hc,price⟩ := geometricTransverseDeterminant K n
  refine ⟨max 1 (c^2),le_max_left ..,?_⟩
  intro F S P geo van R E rk
  have flag := P.secondRadical_normalFlag geo.1 van
  change normalFlag F E R P.hyperplane (finrank K R-finrank K E) at flag
  rw [rk] at flag
  have h := price K F E R P.hyperplane 1 geo.1 (fun z ↦ geo.2.ne_zero (by simp [geometric,z]))
    (by simpa only [Algebra.algebraMap_self,MvPolynomial.map_id] using flag)
  have half : planeHeight E*planeHeight P.hyperplane^(1/2:ℝ)≤c*coeffHeight F^(1/2:ℝ)*planeHeight R := by simpa using h
  have sqhalf (x : ℝ) (hp : 0≤x) : (x^(1/2:ℝ))^2=x := by
    rw [←Real.rpow_mul_natCast hp]; norm_num
  have sq : (planeHeight E * planeHeight P.hyperplane^(1/2:ℝ))^2 ≤
      (c*coeffHeight F^(1/2:ℝ)*planeHeight R)^2 :=
    pow_le_pow_left₀ (mul_nonneg (mulHeight_pos _).le (Real.rpow_nonneg (mulHeight_pos _).le _)) half 2
  simp only [mul_pow,sqhalf (planeHeight P.hyperplane) (mulHeight_pos _).le,
    sqhalf (coeffHeight F) (mulHeight_pos _).le] at sq
  exact sq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (mulHeight_pos _).le) (sq_nonneg _))

/-- Starting with the actual repeated factor, choose the two rational
directions that give the original small-height difference space.
The constant is chosen before the cubic, the flag and the point box. -/
theorem sixActive_rootDifferenceHeight (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (large : 10≤n) (size : b=4 ∨ b=5) (J : ℝ) (hJ : 1≤J) :
    ∃ D≥(1:ℝ), ∀ (F : Poly K n) (S A : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → pencilCase F 6 sixActiveRadical → 1≤B → coeffHeight F≤B^(19/25:ℝ) →
      finrank K S+2=n → finrank K A+b=finrank K S →
      (∀ x∈baseSpace S, eval x (geometric F)=0) →
      baseSpace A=pencilTangentRadical (geometric F) (baseSpace S) →
      B^2≤planeHeight A → pencilHeavyNormal F S A b J →
      ∃ P : PencilRootCoordinates S, let E := P.secondRadical F
        4≤finrank K E ∧ planeHeight E≤D*B^(finrank K E-2) := by
  obtain ⟨c₃,h₃,root₃⟩ := pencilRoot_radicalHeight K n 3 (by decide)
  obtain ⟨c₄,_,root₄⟩ := pencilRoot_radicalHeight K n 4 (by decide)
  obtain ⟨p,_,active⟩ := sixActive_polarHeightAlternatives K n b large size
  obtain ⟨q,_,second⟩ := pencilSecondRadical_height K n
  let d := max J (max (max c₃ c₄) (max p q))
  have jd : J≤d := le_max_left ..
  have cd : max c₃ c₄≤d := (le_max_left ..).trans (le_max_right ..)
  have pq : max p q≤d := (le_max_right ..).trans (le_max_right ..)
  have hd := hJ.trans jd
  refine ⟨d^8,one_le_pow₀ hd,?_⟩
  rintro F S A B geo model big coeff sd ad vanished desc ample ⟨G,a,na,inside,_,dvd,first⟩
  obtain ⟨t,v,w,onto,ker,hv,hw⟩ := pencilNormalPair_frame S sd a na inside
  let P : PencilRootCoordinates S := ⟨a,t,v,w,ker,hv,hw⟩
  let R := P.firstRadical F
  let E := P.secondRadical F
  let r := finrank K S-finrank K R
  let s := finrank K R-finrank K E
  have van (x : Vec K n) (hx : x∈S) : eval x F=0 := by
    let ι := algebraMap K (Alg K)
    exact ι.injective ((MvPolynomial.map_eval ι x F).trans ((vanished _ (Submodule.subset_span ⟨x,hx,rfl⟩)).trans ι.map_zero.symm))
  have out : v∉S := fun h ↦ one_ne_zero (P.normalValues.2.1.symm.trans ((P.mem_tangent v).mp h).2)
  have ranks := G.originalRoot_ranks geo.1 model sd vanished desc size a v w P.normalValues.1 out dvd
  change (b=4 ∧ r=3 ∧ s=0) ∨ (b=5 ∧ ((r=4 ∧ s=0) ∨ (r=3 ∧ (s=0 ∨ s=1)))) at ranks
  have rl := Submodule.finrank_mono (show R≤S from inf_le_left)
  have el := Submodule.finrank_mono (show E≤R from inf_le_left)
  have rd : finrank K R+r=finrank K S := Nat.add_sub_of_le rl
  have ed : finrank K E+s=finrank K R := Nat.add_sub_of_le el
  have posT : 0<coeffHeight F := mulHeight_pos _
  have posH (L : Submodule K (Vec K n)) : 0<planeHeight L := mulHeight_pos _
  have grow {a b : ℝ} (le : a≤b) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      a*x*y≤b*x*y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hx) hy
  have applyRoot (i : ℕ) (c : ℝ) (eq : r=i) (le : c≤d)
      (estimate : planeHeight R^2*planeHeight S^(i-2)≤c*coeffHeight F^i*planeHeight P.hyperplane^i) :
      planeHeight R^2*planeHeight S^(r-2)≤d*coeffHeight F^r*planeHeight P.hyperplane^r := by
    rw [eq]
    exact estimate.trans (grow le _ _ (pow_nonneg posT.le _) (pow_nonneg (posH _).le _))
  have roots : planeHeight R^2*planeHeight S^(r-2)≤d*coeffHeight F^r*planeHeight P.hyperplane^r := by
    have threeFour : r=3 ∨ r=4 := by rcases ranks with h|h <;> grind only
    rcases threeFour with three|four
    · apply applyRoot 3 c₃ three ((le_max_left ..).trans cd)
      have h := root₃ F a t v geo.1 na onto hv (fun x hx ↦ van x (ker ▸ hx))
      rw [ker] at h
      exact h (three ▸ rd)
    · apply applyRoot 4 c₄ four ((le_max_right ..).trans cd)
      have h := root₄ F a t v geo.1 na onto hv (fun x hx ↦ van x (ker ▸ hx))
      rw [ker] at h
      exact h (four ▸ rd)
  have same (z : s=0) : planeHeight E=planeHeight R := congrArg planeHeight
    (Submodule.eq_of_le_of_finrank_le (show E≤R from inf_le_left) (by omega))
  have last (z : s=1) := (second F S P geo van z).trans
    (grow ((le_max_right ..).trans pq) _ _ posT.le (sq_nonneg _))
  have dh : finrank K P.hyperplane+1=n := (P.secondRadical_normalFlag geo.1 van).2.2.1
  have pol := active F S A P.hyperplane geo.1 model.choose_spec.1 sd ad (pencilTangentRadical_ground_le F S A desc) inside dh
  have change := grow ((le_max_left p q).trans pq) _ _ posT.le (posH A).le
  have cases : planeHeight S≤d*coeffHeight F*planeHeight A ∨ b=5 ∧
      (planeHeight P.hyperplane^2≤d*coeffHeight F*planeHeight A ∨
       planeHeight S^2≤d*coeffHeight F*planeHeight A*planeHeight P.hyperplane^2) :=
    pol.imp (fun h ↦ h.trans change) (fun h ↦ ⟨h.1,h.2.imp (fun eq ↦ eq.trans change)
      (fun eq ↦ eq.trans (mul_le_mul_of_nonneg_right change (sq_nonneg _)))⟩)
  have h := pencilRoot_heightBudget hd posT (posH A) (posH S) (posH P.hyperplane) (posH R) (posH E) big coeff ample ranks
    (first.trans (grow jd _ _ (pow_nonneg posT.le _) (sq_nonneg _))) roots same last cases
  have num : 4≤finrank K E ∧ (if b=4 then 3 else 2)≤finrank K E-2 := by
    rcases ranks with ⟨b4,r3,s0⟩|⟨b5,⟨r4,s0⟩|⟨r3,s0|s1⟩⟩ <;> simp [*] <;> omega
  exact ⟨P,num.1,h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ big num.2) (pow_nonneg (zero_le_one.trans hd) 8))⟩

end DimensionGrowth
