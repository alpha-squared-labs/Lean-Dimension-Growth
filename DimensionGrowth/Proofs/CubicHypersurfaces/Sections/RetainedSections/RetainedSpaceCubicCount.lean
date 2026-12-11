/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.ProjectedCubicPoles
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingleBoundaryCubicCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedComponentCounts
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.FramedPlaneDirections
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Ordinary space cubics in the actual retained box in the strong coefficient-height cutoff. The determinant
handles a falling affine degree and a single geometric boundary point. In the
nonsplit case the plane image has a rational affine singular point and
two geometric poles. The singular-plane count applies to that same image. -/

@[expose] public noncomputable section
open Filter NumberField Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The integral-curve statement required from the secant parametrization in
the retained space-cubic estimate, in an arbitrary affine number-field box. -/
def twoBoundarySpaceCubicCount (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C ≥ (1:ℝ), ∀ (T : ℝ), 2 ≤ T → ∀ I : Ideal (Poly K 4),
    IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 3 →
    (¬ ∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ I) →
    (spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))).Nontrivial →
    CardBound {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K I} (C*T^η)

/-- All nonplanar cubics in the retained frame satisfy the count.
An uncounted plane component must have multiple geometric boundary points. -/
theorem ordinaryCubic_frameCases (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (D η ζ : ℝ) (hD : 1 ≤ D) (hη : 0 < η)
    (hζ : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ (m : ℕ) (J : ℝ), 1 ≤ J ∧ ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k]
      (red : 𝓞 K →+* k), Function.Surjective red → 5 < ringChar k → m ≤ ringChar k →
      let P := ((RingHom.ker red).absNorm:ℝ)
      B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) →
      ∀ (f : Poly (𝓞 K) 3) (a : Vec (𝓞 K) 3) (F : TangentResidueFrame red f a),
      f.totalDegree ≤ 3 → eval a f = 0 →
      (let ι := (algebraMap k (Alg k)).comp red
       ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v+ι ∘ a) (map ι f) ≠ 0) →
      3^(finrank ℚ K)*(∏ v, (F.U v)^v.mult) ≤ D*P^(1/2:ℝ) →
      ∀ I : Ideal (Poly K 4), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 3 → X 0 ∉ I →
      scaledCubicPullback F.A F.ρ (affineTranslate a f) ∈ I →
      ∀ T ≥ (1:ℝ), T ≤ D*B^(5/11+ζ) →
      CardBound {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K I} (J*B^(1/11+ζ/3+η)) ∨
        ((spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))).Nontrivial ∧
          ∃ v : Vec K 4, v ≠ 0 ∧ linForm v ∈ I) := by
  obtain ⟨m,R,hm,hR,choose⟩ := ordinaryCurve_boxProjection K 3 (by decide) D (1/9) hD (by norm_num) (by norm_num)
  let N := ((m:ℝ)+1)^finrank ℚ K
  have n1 : 1 ≤ N := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m:ℝ)+1)
  let A := max 2 R
  have a2 : 2 ≤ A := le_max_left ..
  have nd := one_le_mul_of_one_le_of_one_le n1 hD
  obtain ⟨C,hC,plane⟩ := singleBoundaryCubic_planeCount other gain K A η (by linarith) hη
  obtain ⟨H,hH,nonsplitCount⟩ := nonsplitSpaceCubic_planeCount K (η/2) (by positivity)
  let J := max (3*C*(N*D)) (max 6 (3*H))
  have six : 6 ≤ J := (le_max_left ..).trans (le_max_right ..)
  refine ⟨m,J,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (N*D)),plane] with B large count
  intro k _ _ red sur ch char P lo hi f a F deg on ord arch I prime geom dim affine eq T one width
  have two := (le_max_left ..).trans large
  have big := (le_max_right ..).trans large
  have hB : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le hB
  let g₀ := affineTranslate a f
  obtain ⟨g,dg,ir,prim,project,alt,model⟩ := choose I prime geom dim affine k red sur ch char F.π F.b F.ρ F.ram
    F.simple F.unit F.scale F.A (homogeneousComponent 1 g₀) (homogeneousComponent 2 g₀) (homogeneousComponent 3 g₀)
    (homogeneousComponent_mem 1 g₀) (homogeneousComponent_mem 2 g₀) (homogeneousComponent_mem 3 g₀)
    (ordinaryTaylor_noCommon red f a deg on ord) (scaledTaylor_tangent red F.A f a F.tangent)
    (scaledTaylor_mem_of_pullback I F.A F.ρ F.nz f a deg on eq) F.injective F.row₁ F.row₂ F.minor F.U F.upper arch
  let p := planeBoundaryPolynomial g
  have cases : ( (map red g).totalDegree < 3 ∨
      p.natDegree = 3 ∧ projectedBoundaryChart p (RingHom.ker red) ∧ p.Splits ∧
        ∀ x : K, p.IsRoot x → P^(4/9:ℝ) ≤ A*Height.mulHeight₁ x) ∨ (p.natDegree = 3 ∧ ¬ p.Splits ∧
        (spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))).Nontrivial) := by
    rcases alt with drop | ⟨degree,chart,height,split⟩
    · exact Or.inl (Or.inl drop)
    · by_cases hp : p.Splits
      · refine Or.inl (Or.inr ⟨degree,chart,hp,fun x hx ↦ ?_⟩)
        have val := height x hx
        norm_num only [show (1/2:ℝ)*(1-1/9) = 4/9 by norm_num] at val
        exact val.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Height.mulHeight₁_pos x).le)
      · exact Or.inr ⟨degree,hp,Set.not_subsingleton_iff.mp (fun single ↦ hp (split single))⟩
  have w : N*T ≤ N*D*B^(5/11+ζ) := (mul_le_mul_of_nonneg_left width (zero_le_one.trans n1)).trans_eq (mul_assoc ..).symm
  have widthTwo : N*T ≤ B^(2:ℝ) := calc
    _ ≤ N*D*B^(5/11+ζ) := w
    _ ≤ B*B := mul_le_mul big (by simpa using Real.rpow_le_rpow_of_exponent_le hB (by linarith : 5/11+ζ ≤ 1))
      (Real.rpow_nonneg bp.le _) bp.le
    _ = B^(2:ℝ) := by norm_num [pow_two]
  have cap := widthTwo.trans (Real.rpow_le_rpow_of_exponent_le hB a2)
  have pc : P ≤ B^A := calc
    _ ≤ 2*B^(9/22:ℝ) := hi
    _ ≤ B*B := mul_le_mul two (by simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (9/22:ℝ) ≤ 1))
      (Real.rpow_nonneg bp.le _) bp.le
    _ = B^(2:ℝ) := by norm_num [pow_two]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB a2
  obtain ⟨fin,n⟩ := project T one
  have wide := one_le_mul_of_one_le_of_one_le n1 one
  let S := {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K I}
  have original : (S.ncard:ℝ) ≤ 3*((zeroBox (map (algebraMap (𝓞 K) K) g) (N*T)).ncard:ℝ) := by
    simpa only [N,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr n
  have grow : 1 ≤ B^(1/11+ζ/3+η) := Real.one_le_rpow hB (by linarith)
  rcases cases with localCase | ⟨degree,nonsplit,multiple⟩
  case inr =>
    by_cases planar : ∃ v : Vec K 4, v ≠ 0 ∧ linForm v ∈ I
    · exact Or.inr ⟨multiple,planar⟩
    rcases affineCubic_seven_or_small I prime _ fin (fun _ hz ↦ hz.2) with small | points
    · exact Or.inl ⟨fin,(Nat.cast_le.mpr small).trans (by
        push_cast
        exact six.trans (le_mul_of_one_le_right (by linarith) grow))⟩
    have twoN : 2 ≤ N := (show 2 ≤ (m:ℝ)+1 by exact_mod_cast (by omega : 2 ≤ m+1)).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) finrank_pos.ne')
    have twoW := twoN.trans (le_mul_of_one_le_right (zero_le_one.trans n1) one)
    have bound := nonsplitCount I prime dim planar (Classical.choice points) g dg ir model degree nonsplit (N*T) twoW
    have absorb : (N*T)^(η/2) ≤ B^(1/11+ζ/3+η) := calc
      _ ≤ (B^(2:ℝ))^(η/2) := Real.rpow_le_rpow (zero_le_one.trans wide) widthTwo (by positivity)
      _ = B^((2:ℝ)*(η/2)) := (Real.rpow_mul bp.le ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
    refine Or.inl ⟨fin,original.trans ?_⟩
    calc
      _ ≤ 3*(H*((N*T)^(η/2))) := mul_le_mul_of_nonneg_left bound.2 (by norm_num)
      _ = 3*H*((N*T)^(η/2)) := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul ((le_max_right ..).trans (le_max_right ..)) absorb
        (Real.rpow_nonneg (zero_le_one.trans wide) _) (by linarith)
  have bound := count g (N*T) wide cap dg ir k red sur ch pc prim localCase
  have scales := singleBoundaryCubic_scales hB nd hζ (zero_le_one.trans wide) w lo
  refine Or.inl ⟨fin,?_⟩
  calc
    _ ≤ 3*((zeroBox (map (algebraMap (𝓞 K) K) g) (N*T)).ncard:ℝ) := original
    _ ≤ 3*(C*B^η*((N*D)*B^(1/11+ζ/3))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact bound.2.trans (mul_le_mul_of_nonneg_left scales (by positivity))
    _ = 3*C*(N*D)*B^(1/11+ζ/3+η) := by rw [Real.rpow_add bp (1/11+ζ/3)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans grow)

/-- A bound or at least two distinct geometric boundary points. The
degree-drop branch needs no boundary hypothesis. The single-boundary
bound follows entirely from the two determinant inputs. -/
theorem ordinaryCubic_frameAlternative (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (D η ζ : ℝ) (hD : 1 ≤ D) (hη : 0 < η)
    (hζ : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ (m : ℕ) (J : ℝ), 1 ≤ J ∧ ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k]
      (red : 𝓞 K →+* k), Function.Surjective red → 5 < ringChar k → m ≤ ringChar k →
      let P := ((RingHom.ker red).absNorm:ℝ)
      B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) →
      ∀ (f : Poly (𝓞 K) 3) (a : Vec (𝓞 K) 3) (F : TangentResidueFrame red f a),
      f.totalDegree ≤ 3 → eval a f = 0 →
      (let ι := (algebraMap k (Alg k)).comp red
       ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v+ι ∘ a) (map ι f) ≠ 0) →
      3^(finrank ℚ K)*(∏ v, (F.U v)^v.mult) ≤ D*P^(1/2:ℝ) →
      ∀ I : Ideal (Poly K 4), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 3 → X 0 ∉ I →
      scaledCubicPullback F.A F.ρ (affineTranslate a f) ∈ I →
      ∀ T ≥ (1:ℝ), T ≤ D*B^(5/11+ζ) →
      CardBound {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K I} (J*B^(1/11+ζ/3+η)) ∨
        (spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))).Nontrivial := by
  obtain ⟨m,J,hJ,cases⟩ := ordinaryCubic_frameCases other gain K D η ζ hD hη hζ loss
  refine ⟨m,J,hJ,?_⟩
  filter_upwards [cases] with B count
  intro k _ _ red sur ch char P lo hi f a F deg on ord arch I prime geom dim affine eq T one width
  exact (count k red sur ch char lo hi f a F deg on ord arch I prime geom dim affine eq T one width).imp_right And.left

/-- Transfer the full nonplanar cubic estimate back through the retained
congruence frame to the original integral points. -/
theorem retainedNonplanarCubic_count (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K]
    {η ζ : ℝ} (hη : 0 < η) (hζ : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ C ≥ (1:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
      Function.Surjective red → (Fintype.card k).Prime →
      let P := ((RingHom.ker red).absNorm:ℝ)
      B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (r : Vec k 3),
      f.totalDegree = 3 → ordinaryCubicResidue (map red f) r →
      ∀ I : Ideal (Poly K 4), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 3 →
      (¬ ∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ I) →
      affineCubicClosure (map (algebraMap (𝓞 K) K) f) 1 0 ∈ I →
      CardBound (retainedComponentPoints red f B (B^(3/22-ζ)) r I) (C*B^(1/11+ζ/3+η)) := by
  obtain ⟨L,hL,frames⟩ := retainedClass_shortFrame K ζ
  have l1 : 1 ≤ L := by linarith
  obtain ⟨m,J,hJ,alternative⟩ := ordinaryCubic_frameCases other gain K (L^2) η ζ (one_le_pow₀ l1) hη hζ loss
  have grows := tendsto_rpow_atTop (by norm_num : 0 < (9/22:ℝ))
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_ge_atTop L,grows.eventually_gt_atTop (max 5 (m:ℝ)),frames,alternative]
    with B large char frame count
  intro k _ _ red sur hp P lo hi f r deg ordinary I pr geom dim nonplanar inside
  let φ := algebraMap (𝓞 K) K
  let Y := B^(3/22-ζ)
  let S := retainedComponentPoints red f B Y r I
  have one := l1.trans large
  have bp := zero_lt_one.trans_le one
  have pp : 1 ≤ P := (Real.one_le_rpow one (by norm_num)).trans lo
  have norm : P = Fintype.card k := by
    change ((RingHom.ker red).absNorm:ℝ) = _
    exact_mod_cast (RingHom.ker red).absNorm_eq_natCard.trans
      ((Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans Nat.card_eq_fintype_card)
  have charEq : ringChar k = Fintype.card k := ringChar.eq_iff.mpr
    ((CharP.charP_iff_prime_eq_zero hp).mpr (Nat.cast_card_eq_zero k))
  have bigChar : max 5 m < ringChar k := by
    rw [charEq]; exact_mod_cast (char.trans_le (lo.trans_eq norm))
  rcases S.eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · change CardBound S _; rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
  obtain ⟨F,arch,box⟩ := frame k red sur hp lo hi f r a ha.1
  let J₀ := linearChangeIdeal F.projectiveCoordinates I
  obtain ⟨prJ,dimJ,geoJ,eq,points⟩ := F.curveInFrame deg I 3 pr dim inside
  have nplane : ¬ ∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ J₀ := by
    intro plane
    obtain ⟨w,nw,mem⟩ := linearChangeIdeal_plane F.projectiveCoordinates.symm J₀ plane
    exact nonplanar ⟨w,nw,(linearChangeIdeal_mem F.projectiveCoordinates I _).mp mem⟩
  obtain ⟨z₀,_,ha₀⟩ := box a ha.1
  have affine : X 0 ∉ J₀ := fun h ↦ one_ne_zero (by
    simpa only [aeval_X,Fin.cons_zero] using ((points z₀).mpr (ha₀ ▸ ha.2)) _ h)
  have ord := show let ι := (algebraMap k (Alg k)).comp red
      ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v+ι ∘ a) (map ι f) ≠ 0 from by
    simpa only [ordinaryCubicResidue,geometric,MvPolynomial.map_map,← ha.1.2,RingHom.coe_comp,Function.comp_assoc] using ordinary
  let T := L*B^(5/11+ζ)
  let Z := {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K J₀}
  have t2 : 2 ≤ T := hL.trans (le_mul_of_one_le_right (zero_le_one.trans l1) (Real.one_le_rpow one (by linarith)))
  have tD : T ≤ L^2*B^(5/11+ζ) := mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg bp.le _)
  have alts := count k red sur ((le_max_left ..).trans_lt bigChar) ((le_max_right ..).trans bigChar.le)
    lo hi f a F deg.le ha.1.1.1.1 ord (ordinaryQuartic_frameScale pp one l1
      (lo.trans (le_mul_of_one_le_left (zero_le_one.trans pp) l1)) loss arch) J₀ prJ (geoJ geom) dimJ affine eq
      T (by linarith) tD
  have cost : CardBound Z (J*B^(1/11+ζ/3+η)) := alts.resolve_right (fun h ↦ nplane h.2)
  apply integralLifts_count (T := F.toOriginal '' Z) _ ⟨cost.1.image _,
    (Nat.cast_le.mpr (Set.ncard_image_le cost.1)).trans cost.2⟩
  intro x hx
  obtain ⟨z,wz,back⟩ := box x hx.1
  exact ⟨z,⟨wz,(points z).mpr (back ▸ hx.2)⟩,back⟩

/-- The original two-boundary reduction follows as a corollary. -/
theorem retainedOriginalSpaceCubic_count (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (_multiple : twoBoundarySpaceCubicCount K)
    {η ζ : ℝ} (hη : 0 < η) (hζ : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ C ≥ (1:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
      Function.Surjective red → (Fintype.card k).Prime →
      let P := ((RingHom.ker red).absNorm:ℝ)
      B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (r : Vec k 3),
      f.totalDegree = 3 → ordinaryCubicResidue (map red f) r →
      ∀ I : Ideal (Poly K 4), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 3 →
      (¬ ∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ I) →
      affineCubicClosure (map (algebraMap (𝓞 K) K) f) 1 0 ∈ I →
      CardBound (retainedComponentPoints red f B (B^(3/22-ζ)) r I) (C*B^(1/11+ζ/3+η)) :=
  retainedNonplanarCubic_count other gain K hη hζ loss

end DimensionGrowth
