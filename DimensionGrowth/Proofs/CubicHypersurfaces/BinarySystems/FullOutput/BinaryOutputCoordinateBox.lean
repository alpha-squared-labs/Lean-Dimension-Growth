/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.ThreeBinaryDirectionPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.ThreeBinaryDirectionPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryHeightLayers
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSectionHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VariableDegreeSurfaceCut
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes

/-! Original balanced boxes for three coordinate directions with a
complete binary quadratic output. The two normal forms can involve
all the remaining coordinates, and their heights are unrestricted. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates

private theorem linearBox (K : Type) [Field K] [NumberField K] (s : ℕ) :
    ∃ c>(0:ℝ),∀ (U : Submodule K (Vec K s)) (r : ℕ),finrank K U=r+1 → ∀ B≥(1:ℝ),
      CardBound {x∈integralBox K s B | x∈U} (c*B^(r+1)) := by
  obtain ⟨c,hc,pack⟩ := subspaceBox_height_count K s
  refine ⟨2*c,by linarith,?_⟩
  intro U r rk B hu
  have cap := pack U r rk 0 B hu
  refine (cap.weaken ?_).subset ?_
  swap
  · rintro x ⟨hx,hu⟩
    exact ⟨by simpa [translateSet] using hu,hx⟩
  have first : B^r≤B^(r+1) := pow_le_pow_right₀ hu (Nat.le_succ r)
  have second := div_le_self (pow_nonneg (zero_le_one.trans hu) (r+1)) (Height.one_le_mulHeight _ : 1≤planeHeight U)
  exact (mul_le_mul_of_nonneg_left (add_le_add first second) (zero_le_one.trans hc)).trans_eq (by ring)

private theorem outputs_fibre {K : Type} [Field K] [NumberField K] (m : ℕ) :
    ∃ c>(0:ℝ),∀ (L : Vec K (m+3) →ₗ[K] Vec K 2),Function.Surjective L →
      ∀ (H : Vec K 2 → Vec K 3), (∀ x,H x=0 ↔ x=0) → (∀ x y,H x∈K ∙ H y → x∈K ∙ y) →
      ∀ (p : Point K 3) (B : ℝ),1≤B →
        CardBound {x∈integralBox K (m+3) B | ∃ b : K,b≠0 ∧ H (L x)=b • p.rep} (c*B^(m+2)) := by
  obtain ⟨c,pc,box⟩ := linearBox K (m+3)
  refine ⟨c,pc,?_⟩
  intro L sur H base inject p B big
  let X := {x∈integralBox K (m+3) B | ∃ b : K,b≠0 ∧ H (L x)=b • p.rep}
  by_cases ne : X.Nonempty
  swap
  · rw [show {x∈integralBox K (m+3) B | ∃ b : K,b≠0 ∧ H (L x)=b • p.rep}=∅ from Set.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨Set.finite_empty,by simp;positivity⟩
  obtain ⟨x,_,b,nb,bx⟩ := ne
  have nz : L x≠0 := fun h ↦ smul_ne_zero nb p.rep_ne_zero (bx.symm.trans ((base _).mpr h))
  let U := (K ∙ L x).comap L
  have ker := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at ker
  have dim := quotientComap_finrank L sur (K ∙ L x)
  rw [finrank_span_singleton nz] at dim
  exact (box U (m+1) (by change finrank K ↥((K ∙ L x).comap L)=m+1+1;omega) B big).subset <| by
    rintro y ⟨hy,a,na,ay⟩
    refine ⟨hy,inject _ _ (Submodule.mem_span_singleton.mpr ⟨a/b,?_⟩)⟩
    rw [bx,smul_smul,div_mul_cancel₀ _ nb,ay]

@[expose] def solutions {K : Type} [Field K] [NumberField K] {s : ℕ}
    (H : Vec K s → Vec K 3) (G : Vec K s → K) (B : ℝ) : Set (Vec K s × Vec K 3) :=
  {z | z.1∈integralBox K s B ∧ z.2∈integralBox K 3 B ∧ H z.1 ⬝ᵥ z.2 + G z.1=0}

private theorem free_fibre (K : Type) [Field K] [NumberField K] :
    ∃ c>(0:ℝ),∀ (u : Vec K 3) (J B : ℝ),u≠0 → 1≤J → J≤Height.mulHeight u → 1≤B →
      ∀ r : K,CardBound {z∈integralBox K 3 B | u ⬝ᵥ z+r=0} (c*(B+B^2/J)) := by
  obtain ⟨c,pc,est⟩ := heavyFibre (K:=K)
  refine ⟨c,pc,?_⟩
  intro u J B nu hJ lower big r
  apply est B J big hJ u {z∈integralBox K 3 B | u ⬝ᵥ z+r=0} nu lower (fun _ h ↦ h.1)
  intro z hz w hw
  rw [dotProduct_sub,sub_eq_zero]
  exact add_right_cancel (hz.2.trans hw.2.symm)

private theorem layer (K : Type) [Field K] [NumberField K] (m : ℕ) (η : ℝ) (hη : 0<η) :
    ∃ c>(0:ℝ),∀ (L : Vec K (m+3) →ₗ[K] Vec K 2),Function.Surjective L →
      ∀ (Q : Fin 3 → Poly K 2), (∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      ∀ (G : Vec K (m+3) → K) (B J : ℝ),1≤J → J≤B →
      let H (x : Vec K (m+3)) (i : Fin 3) := eval (L x) (Q i)
      CardBound {z∈solutions H G B | H z.1≠0 ∧ J≤Height.mulHeight (H z.1) ∧ Height.mulHeight (H z.1)≤2*J}
        (c*B^((m:ℝ)+4+η)) := by
  obtain ⟨a,pa,conics⟩ := conicTargets publishedCounting_proved K hη
  obtain ⟨b,pb,src⟩ := outputs_fibre (K:=K) m
  obtain ⟨c,pc,free⟩ := free_fibre K
  refine ⟨2*a*b*c,by positivity,?_⟩
  intro L onto Q quad ind G B J one small H
  let V (t : Vec K 2) (i : Fin 3) := eval t (Q i)
  have big := one.trans small
  have bp := zero_lt_one.trans_le big
  have jp := zero_lt_one.trans_le one
  obtain ⟨P,hom,irr,_,van⟩ := threeBinary_outputConic Q quad ind
  obtain ⟨_,base,inject⟩ := binaryQuadricBasis_projective Q quad ind
  let I := {p∈atHeight (hypersurface P) (2*J) | J≤p.mulHeight}
  have indices : CardBound I (a*J^(1+η)) := (conics P hom irr J one).subset (fun _ h ↦ h.1)
  let Y (p : Point K 3) := {x∈integralBox K (m+3) B | ∃ d : K,d≠0 ∧ H x=d • p.rep}
  let fibre (x : Vec K (m+3)) := {z∈integralBox K 3 B | H x ⬝ᵥ z+G x=0}
  let Z (p : I) := {z : Vec K (m+3) × Vec K 3 | z.1∈Y p.val ∧ z.2∈fibre z.1}
  have counts (p : I) : CardBound (Z p) ((b*B^(m+2))*(c*(B+B^2/J))) := by
    apply nested _ (src L onto V base inject p.val B big) (by positivity)
    rintro x ⟨_,d,nd,eq⟩
    change H x=d • p.val.rep at eq
    have nu : H x≠0 := eq ▸ smul_ne_zero nd p.val.rep_ne_zero
    have ht : Height.mulHeight (H x)=p.val.mulHeight := by
      rw [eq,Height.mulHeight_smul_eq_mulHeight _ nd]
      simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.val.mk_rep
    exact free _ J B nu one (ht ▸ p.property.2) big _
  let X := {z∈solutions H G B | H z.1≠0 ∧ J≤Height.mulHeight (H z.1) ∧ Height.mulHeight (H z.1)≤2*J}
  have cover (z) (hz : z∈X) : ∃ p,z∈Z p := by
    obtain ⟨hz₀,nu,lo,hi⟩ := hz
    let p := Projectivization.mk K (H z.1) nu
    obtain ⟨d,dp⟩ := Projectivization.exists_smul_eq_mk_rep K (H z.1) nu
    have pp : p.mulHeight=Height.mulHeight (H z.1) := Projectivization.mulHeight_mk _
    have yes : p∈I := by
      refine ⟨⟨?_,pp ▸ hi⟩,pp ▸ lo⟩
      change eval p.rep P=0
      rw [←show (d:K) • H z.1=p.rep from dp,hom.eval_smul,show eval (H z.1) P=0 from van _,mul_zero]
    refine ⟨⟨p,yes⟩,⟨hz₀.1,(d:K)⁻¹,inv_ne_zero d.ne_zero,?_⟩,hz₀.2⟩
    rw [←show (d:K) • H z.1=p.rep from dp,inv_smul_smul₀ d.ne_zero]
  apply (cardBound_of_set_cover indices X Z cover (by positivity) counts).weaken
  have pay : J*B≤B^2 := by nlinarith [mul_le_mul_of_nonneg_right small bp.le]
  rw [Real.rpow_add jp,Real.rpow_one,show (m:ℝ)+4+η=(m+4:ℕ)+η by push_cast;ring,
    Real.rpow_add bp,Real.rpow_natCast]
  calc
    _ = a*b*c*J^η*(B^(m+2)*(J*B+B^2)) := by field_simp
    _ ≤ a*b*c*B^η*(B^(m+2)*(B^2+B^2)) := by gcongr
    _ = _ := by ring

/-- Uniform original box count for a complete binary quadratic output
in three free coordinate positions. The function of the other variables
may be arbitrary. -/
theorem solutions_bound (K : Type) [Field K] [NumberField K] (m : ℕ) (ε : ℝ) (ep : 0<ε) :
    ∃ C>(0:ℝ),∀ (L : Vec K (m+3) →ₗ[K] Vec K 2),Function.Surjective L →
      ∀ (Q : Fin 3 → Poly K 2),(∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      ∀ (G : Vec K (m+3) → K) (B : ℝ),1≤B →
      CardBound (solutions (fun x i ↦ eval (L x) (Q i)) G B) (C*B^((m:ℝ)+4+ε)) := by
  let η := ε/2
  have pe : 0<η := half_pos ep
  obtain ⟨a,pa,linear⟩ := linearBox K (m+3)
  obtain ⟨c,pc,planes⟩ := free_fibre K
  obtain ⟨d,pd,dyad⟩ := layer K m η pe
  let A := (3:ℝ)^finrank ℚ K
  let D := 1/(η*Real.log 2)+1
  have posA : 0<A := by dsimp [A];positivity
  have posD : 0<D := by dsimp [D];positivity
  refine ⟨a*A^3+A^(m+3)*(2*c)+D*d,by positivity,?_⟩
  intro L sur Q quad ind G B big
  have bp := zero_lt_one.trans_le big
  let H (x : Vec K (m+3)) (i : Fin 3) := eval (L x) (Q i)
  let Y := solutions H G B
  have full (n : ℕ) : CardBound (integralBox K n B) (A^n*B^n) := by
    simpa [A] using supportedIntegralBox_count K (Finset.univ : Finset (Fin n)) big
  have dim : finrank K L.ker=m+1 := by
    have d := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at d
    omega
  have eq := (binaryQuadricBasis_projective Q quad ind).2.1
  let base := {z∈Y | L z.1=0}
  have centre : CardBound base ((a*A^3)*B^(m+4)) := by
    have bnd := nested (fun _ : Vec K (m+3) ↦ integralBox K 3 B) (linear L.ker m dim B big)
      (by positivity : 0≤A^3*B^3) (fun _ _ ↦ full 3)
    apply (bnd.weaken (show a*B^(m+1)*(A^3*B^3)=(a*A^3)*B^(m+4) by ring).le).subset
    exact fun z h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2.1⟩
  let high := {z∈Y | H z.1≠0 ∧ B≤Height.mulHeight (H z.1)}
  have tall : CardBound high ((A^(m+3)*(2*c))*B^(m+4)) := by
    let fibre (x : Vec K (m+3)) := {z∈integralBox K 3 B | H x≠0 ∧ B≤Height.mulHeight (H x) ∧ H x ⬝ᵥ z+G x=0}
    have per (x : Vec K (m+3)) : CardBound (fibre x) ((2*c)*B) := by
      by_cases active : H x≠0 ∧ B≤Height.mulHeight (H x)
      · have small := planes (H x) B B active.1 big active.2 big (G x)
        apply (small.weaken (show c*(B+B^2/B)≤2*c*B by field_simp;linarith)).subset
        exact fun z hz ↦ ⟨hz.1,hz.2.2.2⟩
      have empty : fibre x=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z hz ↦ active ⟨hz.2.1,hz.2.2.1⟩)
      rw [empty];exact ⟨Set.finite_empty,by simp;positivity⟩
    have bnd := nested fibre (full (m+3)) (by positivity) (fun x _ ↦ per x)
    apply (bnd.weaken (show (A^(m+3)*B^(m+3))*(2*c*B)=(A^(m+3)*(2*c))*B^(m+4) by ring).le).subset
    exact fun z hz ↦ ⟨hz.1.1,hz.1.2.1,hz.2.1,hz.2.2,hz.1.2.2⟩
  let low := {z∈Y | H z.1≠0 ∧ Height.mulHeight (H z.1)≤B}
  obtain ⟨t,lo,hi⟩ := exists_nat_pow_near big (by norm_num : (1:ℝ)<2)
  let J (i : Fin (t+1)) := (2:ℝ)^i.val
  let bins (i : Fin (t+1)) := {z∈Y | H z.1≠0 ∧ J i≤Height.mulHeight (H z.1) ∧ Height.mulHeight (H z.1)≤2*J i}
  have bin (i) : CardBound (bins i) (d*B^((m:ℝ)+4+η)) :=
    dyad L sur Q quad ind G B (J i) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) ((pow_le_pow_right₀
      (by norm_num : (1:ℝ)≤2) (Nat.le_of_lt_succ i.isLt)).trans lo)
  have small : CardBound low ((D*d)*B^((m:ℝ)+4+ε)) := by
    refine (cardBound_of_finite_cover low bins ?_ bin).weaken ?_
    · rintro z ⟨hz,nu,bound⟩
      obtain ⟨j,lj,hj⟩ := exists_nat_pow_near (Height.one_le_mulHeight (H z.1)) (by norm_num : (1:ℝ)<2)
      have jt : j<t+1 := by
        by_contra! ge
        exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ge).trans (lj.trans bound))
      exact ⟨⟨j,jt⟩,hz,nu,lj,by simpa [J,pow_succ',mul_comm] using hj.le⟩
    · rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ (D*B^η)*(d*B^((m:ℝ)+4+η)) := mul_le_mul_of_nonneg_right (dyadicLevels_bound big pe lo) (by positivity)
        _ = _ := by rw [show (m:ℝ)+4+ε=η+((m:ℝ)+4+η) by dsimp [η];ring,Real.rpow_add bp η ((m:ℝ)+4+η)];ring
  have enlarge : B^(m+4)≤B^((m:ℝ)+4+ε) := by
    rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_le big;push_cast;linarith
  refine (((centre.union tall).union small).weaken ?_).subset ?_
  · have u := mul_le_mul_of_nonneg_left enlarge (show 0≤a*A^3 by positivity)
    have v := mul_le_mul_of_nonneg_left enlarge (show 0≤A^(m+3)*(2*c) by positivity)
    calc
      _ ≤ a*A^3*B^((m:ℝ)+4+ε)+(A^(m+3)*(2*c))*B^((m:ℝ)+4+ε)+(D*d)*B^((m:ℝ)+4+ε) := add_le_add (add_le_add u v) le_rfl
      _ = _ := by ring
  · intro z hz
    by_cases zero : H z.1=0
    · exact Or.inl (Or.inl ⟨hz,(eq _).mp zero⟩)
    rcases le_total B (Height.mulHeight (H z.1)) with h|h
    · exact Or.inl (Or.inr ⟨hz,zero,h⟩)
    · exact Or.inr ⟨hz,zero,h⟩

end DimensionGrowth.BinaryOutputCoordinates
