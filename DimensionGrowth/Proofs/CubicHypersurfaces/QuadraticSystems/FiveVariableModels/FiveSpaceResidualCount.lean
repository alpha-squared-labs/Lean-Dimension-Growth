/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.InvariantResidualHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates

/-! Counting a split-polar hyperplane with wholly vanishing original
trace, away from the one geometric tangent hyperplane. The replacement
boundary is computed from an actual short integral direction. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Count the whole quadric section on W. Divisibility deals with
the complement of the proper boundary, whose closed part is a
linear space of ambient codimension at least two. -/
theorem smallRadical_quadricBoundaryImage (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (D η : ℝ) (one : 1 ≤ D) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∀ (Q : Poly K n) (W H U : Submodule K (Vec K n)) (B : ℝ),
      2 ≤ B → finrank K W+1=n → finrank K H+1=n → ¬W ≤ H → U ≤ W ⊓ H →
      planeHeight W ≤ D*B^D → planeHeight H ≤ D*B^D → planeHeight U ≤ D*B^D →
      Q.IsHomogeneous 2 → coeffHeight Q ≤ D*B^D → (∃ z ∈ W ⊓ H, eval z Q≠0) →
      (∀ z ∈ W ⊓ H, ∀ u ∈ U, eval (z+u) Q=eval z Q) →
      CardBound (U.mkQ '' ((W:Set _) ∩ zeroBox Q B)) (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨f,divide⟩ := flag K n 2 D η one pos
  obtain ⟨d,hd,trace⟩ := smallRadical_linearTraceImage lattice K n η pos
  let c := max 1 f
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨c+d,add_pos hc hd,?_⟩
  intro Q W H U B big dimW dimH diff sub wSize hSize uSize quad qSize proper inv
  have strict : W ⊓ H < W := lt_of_le_of_ne inf_le_left fun eq ↦ diff (eq ▸ (inf_le_right : W ⊓ H ≤ H))
  have lt := Submodule.finrank_lt_finrank_of_lt strict
  obtain raw := divide W H U Q B big sub dimH diff wSize hSize uSize quad qSize proper inv
  have realDim : (finrank K W:ℝ)+1=n := by exact_mod_cast dimW
  rw [show (finrank K W:ℝ)-finrank K U-1+η = (n:ℝ)-finrank K U-2+η by linarith] at raw
  have closed := trace U (W ⊓ H) B sub (by omega) big
  apply ((raw.union closed).subset (S:=U.mkQ '' ((W:Set _) ∩ zeroBox Q B)) ?_).weaken
  · rw [add_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 f) (Height.mulHeight_pos _).le)
      (Real.rpow_nonneg (by linarith : 0 ≤ B) _)) le_rfl
  · rintro _ ⟨x,⟨wx,hx⟩,rfl⟩
    by_cases on : x ∈ H
    · exact Or.inr ⟨x,⟨⟨wx,on⟩,hx.1⟩,rfl⟩
    · exact Or.inl ⟨x,⟨wx,on,hx⟩,rfl⟩

/-- On one retained split factor, take a box point off the common
trace and the geometric tangent to build the residual. If a short
direction has active restricted polar then its controlled-height
Hessian normal supplies the boundary. The other case is invariant
under the whole short space. -/
theorem smallRadical_residualOpenImage (lattice : Claim.latticeMinima) (divide : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) (D η : ℝ) (one : 1 ≤ D) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (A W : Submodule K (Vec K n)) (a h : Vec K n) (B : ℝ)
      (S H : Submodule (Alg K) (Vec (Alg K) n)) (r : ℕ), geoForm 3 F → 2 ≤ B → a ≠ 0 →
      finrank K W+1=n → A ≤ W → (∀ u ∈ A, a ⬝ᵥ u=0) → (A:Set _) ⊆ singularCone F →
      (∀ z ∈ W, a ⬝ᵥ z=0 → eval z F=0) → h ∈ A → h ∉ vertex F → (∀ z ∈ W, eval z (polar F h)=0) →
      directionalRank F A=2 → normalFlag (geometric F) (baseSpace A) S H r → 0 < r →
      S ≤ baseSpace W → (∀ z ∈ S, extendVec (algebraMap K (Alg K)) a ⬝ᵥ z=0) →
      let U := integralBoxSpan A ((2:ℝ)^finrank ℚ K*B)
      planeHeight W ≤ D*B^D → planeHeight U ≤ D*B^D → Height.mulHeight a ≤ D*B^D → coeffHeight F ≤ D*B^D →
      CardBound (U.mkQ '' {x | x ∈ W ∧ a ⬝ᵥ x≠0 ∧ x ∈ zeroBox F B ∧ extendVec (algebraMap K (Alg K)) x ∉ H})
        (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  classical
  obtain ⟨p,hp,qHeight⟩ := traceResidualQuadric_height K n hn
  obtain ⟨q,hq,nHeight⟩ := quadric_normalHeight K n hn
  let R := (2:ℝ)^finrank ℚ K
  let J := p*D^2
  let e := D*2+2
  let M := max (max D (e+1)) (max J (q*J*R))
  have dM : D ≤ M := (le_max_left ..).trans (le_max_left ..)
  have eM : e+1 ≤ M := (le_max_right ..).trans (le_max_left ..)
  have jM : J ≤ M := (le_max_left ..).trans (le_max_right ..)
  have nM : q*J*R ≤ M := (le_max_right ..).trans (le_max_right ..)
  have mOne := one.trans dM
  obtain ⟨b,hb,boundary⟩ := smallRadical_quadricBoundaryImage lattice divide K n M η mOne pos
  obtain ⟨i,hi,inactive⟩ := smallRadical_invariantHyperplaneImage K n η pos
  refine ⟨max i b,hi.trans_le (le_max_left ..),?_⟩
  intro F A W a h B S H r geo big na dim inside ann sing van hh nv lost two flag positive span geomAnn U wSize uSize aSize fSize
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have weight {v w : ℝ} (le : v ≤ w) : v*planeHeight U*B^((n:ℝ)-finrank K U-2+η) ≤
      w*planeHeight U*B^((n:ℝ)-finrank K U-2+η) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (Height.mulHeight_pos _).le) (Real.rpow_nonneg bp.le _)
  have ro : 1 ≤ R := one_le_pow₀ (by norm_num)
  have sub : U ≤ A := integralBoxSpan_le ..
  let X := {x | x ∈ W ∧ a ⬝ᵥ x≠0 ∧ x ∈ zeroBox F B ∧ extendVec (algebraMap K (Alg K)) x ∉ H}
  change CardBound (U.mkQ '' X) _
  rcases X.eq_empty_or_nonempty with empty | ⟨s,sw,off,root,transverse⟩
  · rw [empty,Set.image_empty]
    exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; simpa using (weight (hi.le.trans (le_max_left i b)))⟩
  rcases shortPolar_activeGenerator F A W (R*B) with trivialPolars | ⟨u,hu,short,active⟩
  · have small := inactive F U W B geo dim (sub.trans inside) (fun _ mem ↦ sing (sub mem)) trivialPolars big
    exact (small.subset (S:=U.mkQ '' X) (Set.image_mono fun z hz ↦ ⟨hz.1,hz.2.2.1⟩)).weaken (weight (le_max_left ..))
  let Q := traceResidualQuadric F a s
  let N := (quadricHessian K n Q)*ᵥ u
  let T := (dotProductEquiv K _ N).ker
  obtain ⟨⟨z,zw,activeN⟩,kills,invariant⟩ := residualPencil_commonBoundary geo.1 A W a s sw off root.2 van inside ann sing
    two hh nv lost hu active
  change N ⬝ᵥ z≠0 at activeN
  have nz : N≠0 := fun zero ↦ activeN (by rw [zero,zero_dotProduct])
  have proper := normalFlag_residualNormalWitness geo.1 A W flag positive a s span geomAnn off transverse hu nz
  have homQ : Q.IsHomogeneous 2 := traceResidualQuadric_homogeneous geo.1 a s
  have mono {C d : ℝ} (cM : C ≤ M) (lM : d ≤ M) : C*B^d ≤ M*B^M :=
    mul_le_mul cM (Real.rpow_le_rpow_of_exponent_le bo lM) (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
  have jSize : coeffHeight Q ≤ J*B^e := calc
    _ ≤ p*coeffHeight F*Height.mulHeight a*B^2 := qHeight F a s B geo.1 na bo root.1
    _ ≤ p*(D*B^D)*(D*B^D)*B^2 := by gcongr
    _ = _ := by
      dsimp only [J,e]
      rw [Real.rpow_add bp (D*2) 2,show B^(D*2)=(B^D)^2 from Real.rpow_mul_natCast bp.le D 2,
        show B^(2:ℝ)=B^(2:ℕ) from Real.rpow_natCast ..]; ring
  have ns : planeHeight T ≤ M*B^M := calc
    _ ≤ Height.mulHeight N := hyperplane_height_le_givenNormal T N nz rfl
    _ ≤ q*coeffHeight Q*Height.mulHeight u := nHeight Q u homQ
    _ ≤ q*(J*B^e)*(R*B) := by
      have us := height_of_integralWidth u (one_le_mul_of_one_le_of_one_le ro bo) fun j ↦ ⟨short.1 j,short.2 j⟩
      gcongr
    _ = (q*J*R)*B^(e+1) := by rw [Real.rpow_add_one bp.ne']; ring
    _ ≤ _ := mono nM eM
  have tDim : finrank K T+1=n := by
    simpa only [T,finrank_fin_fun] using (dotProductEquiv K _ N).finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv K _).map_ne_zero_iff.mpr nz)
  have count := boundary Q W T U B big dim tDim (fun le ↦ activeN (le zw))
    (fun v hv ↦ ⟨inside (sub hv),kills _ (sub hv)⟩) (wSize.trans (mono dM dM)) ns (uSize.trans (mono dM dM))
    homQ (jSize.trans (mono jM (by linarith))) proper (fun x hx v hv ↦ invariant x hx.1 hx.2 v (sub hv))
  apply (count.subset (S:=U.mkQ '' X) (Set.image_mono ?_)).weaken
  · exact weight (le_max_right ..)
  · rintro x ⟨wx,ax,box,_⟩
    have eq := residual_normalEquation geo.1 W a s sw off root.2 van x wx
    rw [box.2,mul_zero] at eq
    exact ⟨wx,box.1,(mul_eq_zero.mp eq.symm).resolve_left ax⟩

end DimensionGrowth
