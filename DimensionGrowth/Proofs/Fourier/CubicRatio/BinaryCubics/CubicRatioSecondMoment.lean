/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Local
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticWeights
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FourthMomentOrthogonality
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineSums
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicWeilCoordinates
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalBoundarySmooth

/-! The horizontal second moment of the original cubic ratio phase, over
each finite extension and at every fixed value of its final frequency. -/

public noncomputable section
open scoped Classical ComplexConjugate
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private def ratioCoefficientSum (ψ : AddChar k ℂ) (U κ a : k) : ℂ :=
  ∑ r ∈ quadricZeroCentreRatios k, ψ ((U/(r*(1-r)))*a-κ*r)

private theorem ratioCoefficientMoment (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (U κ : k) (unit : U ≠ 0) :
    ∑ a : k, ‖ratioCoefficientSum ψ U κ a‖^2 ≤ 2 * residueSize k^2 := by
  classical
  let V := quadricZeroCentreRatios k
  let f (r : k) := U/(r*(1-r))
  let F (s : k) := V.filter fun r ↦ f r = s
  let g (s : k) := ∑ r ∈ F s, ψ (-(κ*r))
  have grid : ∀ r ∈ V, f r ∈ (Finset.univ : Finset k) := fun _ _ ↦ Finset.mem_univ _
  have group (a : k) : ratioCoefficientSum ψ U κ a = ∑ s : k, ψ (a*s)*g s := by
    unfold ratioCoefficientSum
    rw [←Finset.sum_fiberwise_of_maps_to grid]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have eq := (Finset.mem_filter.mp hr).2
    change ψ (f r*a-κ*r) = ψ (a*s)*ψ (-(κ*r))
    rw [eq,mul_comm,sub_eq_add_neg,ψ.map_add_eq_mul]
  have cap (s : k) : ‖g s‖^2 ≤ 2*((F s).card : ℝ) := by
    have leg : ‖g s‖ ≤ ((F s).card : ℝ) := (norm_sum_le ..).trans_eq (by simp)
    have count : ((F s).card : ℝ) ≤ 2 := by exact_mod_cast zeroLine_ratio_fibre U s unit
    exact (pow_le_pow_left₀ (norm_nonneg _) leg 2).trans (by
      rw [pow_two]; gcongr)
  have tot : ∑ s : k, ((F s).card : ℝ) = V.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise grid).symm
  simp_rw [group]
  rw [scalarParseval ψ nt]
  have sumcap : ∑ s : k, ‖g s‖^2 ≤ 2*residueSize k := calc
    _ ≤ ∑ s : k, 2*((F s).card:ℝ) := Finset.sum_le_sum fun s _ ↦ cap s
    _ = 2*(V.card:ℝ) := by rw [←Finset.mul_sum,tot]
    _ ≤ _ := by unfold residueSize; gcongr; exact_mod_cast Finset.card_le_univ V
  exact (mul_le_mul_of_nonneg_left sumcap (show 0 ≤ residueSize k from Nat.cast_nonneg _)).trans_eq (by ring)

private theorem cubicLevelBound {m : ℕ} (hm : 0 < m) (P : Poly k m) (deg : P.totalDegree = 3) (a : k) :
    (Finset.univ.filter fun x : Vec k m ↦ eval x P = a).card ≤ 3 * (Fintype.card k)^(m-1) := by
  classical
  let Q := P-MvPolynomial.C a
  have nz : Q ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp e
    rw [eq,totalDegree_C] at deg
    contradiction
  have dQ : Q.totalDegree ≤ 3 := (totalDegree_sub_C_le P a).trans deg.le
  let q := Fintype.card k
  have pos : 0 < q := Fintype.card_pos
  let N := (Finset.univ.filter fun x : Vec k m ↦ eval x P = a).card
  have z := schwartz_zippel_totalDegree nz (Finset.univ : Finset k)
  have grid : Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset k)) = Finset.univ := by ext; simp
  rw [grid,Finset.card_univ] at z
  have qp : 0 < (q : ℚ≥0) := by exact_mod_cast pos
  have scaled : N*q ≤ Q.totalDegree * q^m := by
    have h := (div_le_div_iff₀ (pow_pos qp _) qp).mp z
    simp only [Q,map_sub,eval_C,sub_eq_zero] at h
    exact_mod_cast h
  change N ≤ 3*q^(m-1)
  apply le_of_mul_le_mul_right ?_ pos
  calc
    _ ≤ 3*q^m := scaled.trans (Nat.mul_le_mul_right _ dQ)
    _ = _ := by rw [mul_assoc,←pow_succ, Nat.sub_add_cancel hm]

private theorem cubicRatioFrequencyMoment {m : ℕ} (hm : 0 < m) (P : Poly k m)
    (deg : P.totalDegree = 3) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (U κ : k) (unit : U ≠ 0) :
    ∑ l : Vec k m, ‖singleFT ψ (fun x ↦ ratioCoefficientSum ψ U κ (eval x P)) l‖^2 ≤
      6 * residueSize k^(2*m+1) := by
  classical
  let q := residueSize k
  let b (a : k) := ratioCoefficientSum ψ U κ a
  let g (x : Vec k m) := b (eval x P)
  have fourier : ∑ l : Vec k m, ‖singleFT ψ g l‖^2 = q^m * ∑ x, ‖g x‖^2 := by
    apply Complex.ofReal_injective
    simpa only [q,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum,
      Complex.ofReal_pow,Complex.ofReal_mul,residueSize,Complex.ofReal_natCast] using fourierParseval ψ nt g
  have localBound : ∑ x, ‖g x‖^2 ≤ (3*q^(m-1)) * ∑ a : k, ‖b a‖^2 := by
    change (∑ x : Vec k m, ‖b (eval x P)‖^2) ≤ _
    rw [←Finset.sum_fiberwise' Finset.univ (fun x : Vec k m ↦ eval x P) (fun a ↦ ‖b a‖^2),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    simp only [Finset.sum_const,nsmul_eq_mul]
    gcongr
    dsimp [q,residueSize]
    exact_mod_cast cubicLevelBound hm P deg a
  have qp : 0 ≤ q := Nat.cast_nonneg _
  change (∑ l, ‖singleFT ψ g l‖^2) ≤ _
  rw [fourier]
  calc
    _ ≤ q^m * ((3*q^(m-1)) * (2*q^2)) := by
      gcongr
      exact localBound.trans (mul_le_mul_of_nonneg_left (ratioCoefficientMoment ψ nt U κ unit) (by positivity))
    _ = 6*(q^m * q^(m-1) * q^2) := by ring
    _ = _ := by rw [←pow_add,←pow_add]; congr 2; omega

variable {E : Type} [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]

omit [Fintype k] in
private theorem cubicRatioTrace {m : ℕ} (P : Poly k m) (U : k) (j : E →ₐ[k] Alg k)
    (ψ : AddChar k ℂ) (l : Vec E m) (κ : E) :
    extensionSum (ratioPhase P U) j ψ (Fin.snoc l κ) =
      singleFT (extendChar ψ) (fun x ↦ ratioCoefficientSum (extendChar ψ) (algebraMap k E U) κ
        (eval x (MvPolynomial.map (algebraMap k E) P))) l := by
  classical
  let Ψ := extendChar (E := E) ψ
  let Pe := MvPolynomial.map (algebraMap k E) P
  have inv (a : E) : geometricValue j (j a) = a := Function.leftInverse_invFun j.injective a
  have unit : geometricValue j 1 = 1 := by simpa only [map_one] using inv 1
  have head (x : Vec E m) (r : E) : front (n:=1) (extendVec j.toRingHom (Fin.snoc x r)) = extendVec j.toRingHom x := by
    funext i
    change j ((Fin.snoc (α:=fun _ : Fin (m+1) ↦ E) x r) i.castSucc) = j (x i)
    simp
  have tail (x : Vec E m) (r : E) : extendVec j.toRingHom (Fin.snoc x r) (Fin.last m) = j r := by
    simp [extendVec]
  have ev (x : Vec E m) : eval (extendVec j.toRingHom x) (geometric P) = j (eval x Pe) := by
    change _ = j.toRingHom (eval x Pe)
    rw [MvPolynomial.map_eval]
    simp only [Pe,geometric,MvPolynomial.map_map]
    have comp : j.toRingHom.comp (algebraMap k E) = algebraMap k (Alg k) := RingHom.ext j.commutes
    rw [comp]
    rfl
  have dt (x : Vec E m) : dot (extendVec j.toRingHom l) (extendVec j.toRingHom x) = j (dot l x) := by
    simp [dot,extendVec]
  let cross (r : E) (x : Vec E m) := algebraMap k E U / (r*(1-r)) * eval x Pe - κ*r
  have val (x : Vec E m) (r : E) : geometricValue j ((ratioPhase P U).value
      (extendVec j.toRingHom (Fin.snoc l κ)) (extendVec j.toRingHom (Fin.snoc x r))) =
      cross r x + dot l x := by
    apply Eq.trans _ (inv _)
    apply congrArg (geometricValue j)
    simp only [ratioPhase,tail,head,ev,dt,cross,map_add,map_sub,map_mul,map_div₀,map_one,j.commutes]
    ring
  have openAt (x : Vec E m) (r : E) : extendVec j.toRingHom (Fin.snoc x r) ∈
      (ratioPhase P U).domain (extendVec j.toRingHom (Fin.snoc l κ)) ↔ r≠0 ∧ r≠1 := by
    change _ ≠ 0 ∧ _ ≠ 1 ↔ _
    change j ((Fin.snoc x r : Vec E (m+1)) (Fin.last m)) ≠ 0 ∧ j ((Fin.snoc x r : Vec E (m+1)) (Fin.last m)) ≠ 1 ↔ _
    simp only [Fin.snoc_last,map_ne_zero]
    simp only [ne_eq, map_eq_one_iff j j.injective]
  unfold extensionSum singleFT
  rw [←(Fin.snocEquiv (fun _ : Fin (m+1) ↦ E)).sum_comp,Fintype.sum_prod_type]
  simp_rw [ratioCoefficientSum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  unfold quadricZeroCentreRatios
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  change (∑ x : Vec E m, if extendVec j.toRingHom (Fin.snoc x r) ∈ _ then
    (quadraticChar E (geometricValue j 1):ℂ) * Ψ (geometricValue j ((ratioPhase P U).value
    (extendVec j.toRingHom (Fin.snoc l κ)) (extendVec j.toRingHom (Fin.snoc x r)))) else 0) = _
  simp only [openAt,unit,map_one,Int.cast_one,one_mul,val]
  by_cases hr : r ≠ 0 ∧ r ≠ 1
  · simp only [ite_eq_left hr,AddChar.map_add_eq_mul]; rfl
  · simp [hr]

/-- The second moment in the original linear frequencies at a fixed ratio
frequency. The estimate holds over every finite extension, for all cubics
of degree three, including the reduced binary and ternary cases of `Claim.cubicRatio`. -/
theorem cubicRatio_extensionSecondMoment {m : ℕ} (hm : 0 < m) (P : Poly k m)
    (deg : P.totalDegree = 3) (U : k) (unit : U ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (j : E →ₐ[k] Alg k) (κ : E) :
    ∑ l : Vec E m, ‖extensionSum (ratioPhase P U) j ψ (Fin.snoc l κ)‖^2 ≤
      6 * residueSize E^(2*m+1) := by
  have nte : extendChar (E := E) ψ ≠ 1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨x,hx⟩ := Algebra.trace_surjective k E a
    exact AddChar.ne_one_iff.mpr ⟨x,by change ψ (Algebra.trace k E x) ≠ 1; rwa [hx]⟩
  have d : (MvPolynomial.map (algebraMap k E) P).totalDegree = 3 := by
    simpa only [totalDegree,support_map_of_injective _ (algebraMap k E).injective] using deg
  simp_rw [cubicRatioTrace]
  exact cubicRatioFrequencyMoment hm _ d _ nte _ κ ((map_ne_zero _).mpr unit)


private theorem smoothRatioInner {m : ℕ} (P : Poly k m) (hom : P.IsHomogeneous 3)
    (nz : P≠0) (smooth : singularCone (geometric P) ⊆ {0}) (pc : Nat.Coprime 3 (ringChar k))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (t : k) (ht : t≠0) (l : Vec k m) :
    ‖∑ x : Vec k m, ψ (t * eval x P + dot l x)‖ ≤ (2:ℝ)^m * residueSize k^((m:ℝ)/2) := by
  classical
  let L := t⁻¹ • linForm l
  let G := P+L
  have lin : (linForm l).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X k i).C_mul _)
  have ld : L.totalDegree < 3 := (totalDegree_smul_le ..).trans_lt (lin.totalDegree_le.trans_lt (by decide))
  have gd : G.totalDegree = 3 :=
    (totalDegree_add_eq_left_of_totalDegree_lt (show L.totalDegree < P.totalDegree from (hom.totalDegree nz) ▸ ld)).trans
      (hom.totalDegree nz)
  have inf : atInfinity G = geometric P := by
    rw [atInfinity,gd,show G = P+L from rfl,map_add,homogeneousComponent_eq_zero 3 _ ld,add_zero,
      homogeneousComponent_eq_self hom]
  have eq (x : Vec k m) : t * eval x G = t*eval x P + dot l x := by
    rw [show G = P+L from rfl,map_add,mul_add]
    change _ + t * eval x (t⁻¹ • linForm l) = _
    simp [smul_eq_C_mul,linForm,dot,ht]
  have est := WeilDeformation.smoothLeadingFormSum_proved k m G (ψ.mulShift t)
    ((AddChar.IsPrimitive.of_ne_one nt) ht) (by omega) (gd ▸ pc) (inf ▸ smooth)
  simpa only [phaseSum,Set.mem_univ,ite_true,AddChar.mulShift_apply,eq,gd,Nat.reduceSub,Nat.cast_pow,
    Nat.cast_ofNat] using est

/-- The pointwise conclusion of `Claim.cubicRatio` for every projectively smooth cubic in
two or three variables. In three variables the smooth-leading-form bound
in fact saves another half power. -/
theorem cubicRatio_smoothPointwise {m : ℕ} (arity : m=2 ∨ m=3) (P : Poly k m)
    (hom : P.IsHomogeneous 3) (nz : P≠0) (smooth : singularCone (geometric P) ⊆ {0})
    (pc : Nat.Coprime 3 (ringChar k)) (U : k) (hu : U≠0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (z : Vec k (m+1)) :
    ‖extensionSum (ratioPhase P U) (Algebra.ofId k (Alg k)) ψ z‖ ≤ 8 * residueSize k^m := by
  classical
  let q := residueSize k
  let l := Fin.init z
  let κ := z (Fin.last m)
  let V := quadricZeroCentreRatios k
  let t (r : k) := U/(r*(1-r))
  have split : Fin.snoc l κ = z := Fin.snoc_init_self z
  have trace : extensionSum (ratioPhase P U) (Algebra.ofId k (Alg k)) ψ z =
      ∑ r ∈ V, (∑ x : Vec k m, ψ (t r * eval x P + dot l x))*ψ (-(κ*r)) := by
    conv_lhs => rw [←split,cubicRatioTrace]
    have char : extendChar (E:=k) ψ = ψ := by ext a; simp [extendChar]
    simp only [char,Algebra.algebraMap_self,map_id,singleFT,ratioCoefficientSum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro x _
    simp only [←ψ.map_add_eq_mul]
    congr 1
    change t r*eval x P-κ*r+dot l x = _
    ring
  have q1 : 1 ≤ q := by change (1:ℝ) ≤ Fintype.card k; exact_mod_cast Fintype.card_pos (α:=k)
  have bound : ‖extensionSum (ratioPhase P U) (Algebra.ofId k (Alg k)) ψ z‖ ≤
      q*((2:ℝ)^m * q^((m:ℝ)/2)) := calc
    _ ≤ ∑ r ∈ V, ‖(∑ x : Vec k m, ψ (t r*eval x P+dot l x))*ψ (-(κ*r))‖ := trace ▸ norm_sum_le ..
    _ ≤ ∑ _r ∈ V, ((2:ℝ)^m * q^((m:ℝ)/2)) := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hr).2
      rw [norm_mul,AddChar.norm_apply,mul_one]
      exact smoothRatioInner P hom nz smooth pc ψ nt _ (div_ne_zero hu (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))) l
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have q0 := q1.trans' (by norm_num : (0:ℝ) ≤ 1)
      gcongr
      change (V.card:ℝ) ≤ Fintype.card k
      exact_mod_cast Finset.card_le_univ V
  apply bound.trans
  rcases arity with rfl|rfl
  · norm_num
    nlinarith [sq_nonneg q]
  · have power : q^((3:ℝ)/2) ≤ q^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le q1 (by norm_num)
    rw [Real.rpow_two] at power
    calc
      _ ≤ q*(8*q^2) := by norm_num; gcongr
      _ = _ := by change q*(8*q^2)=8*q^3; ring


private theorem squarefreeBinaryCubicSmooth {K : Type} [Field K] [Infinite K] (P : Poly K 2)
    (hom : P.IsHomogeneous 3) (sq : Squarefree P) : singularCone P ⊆ {0} := by
  classical
  obtain ⟨a,b,c,d,_,_,_,_,_,_,top,_⟩ := binaryCubic_coefficients P (hom.totalDegree sq.ne_zero)
  rw [homogeneousComponent_eq_self hom] at top
  have noSquare (L T : Poly K 2) (e : P = (L*L)*T) (van : eval (0 : Vec K 2) L=0) : False :=
    ((sq L ⟨T,e⟩).map (eval (0 : Vec K 2))).ne_zero van
  intro z hit
  by_contra unzero
  change z ≠ 0 at unzero
  by_cases z1 : z 1 = 0
  · have z0 : z 0 ≠ 0 := by
      intro e; apply unzero; funext i; fin_cases i <;> assumption
    have ev := hit.1
    have dy := hit.2 1
    rw [top] at ev dy
    simp [z1] at ev
    simp [z1,pderiv_X] at dy
    have az : a=0 := ev.resolve_right z0
    have bz : b=0 := dy.resolve_right z0
    exact noSquare (X 1) (C c*X 0+C d*X 1) (by rw [top,az,bz]; simp; ring) (by simp)
  · let r := (z 1)⁻¹*z 0
    have coord : (z 1)⁻¹ • z = (![r,1] : Vec K 2) := by
      funext i
      fin_cases i <;> simp [r,z1]
    have normHit : (![r,1] : Vec K 2) ∈ singularCone P := by
      rw [←coord]
      refine ⟨(hom.eval_smul _ _).trans (by rw [hit.1,mul_zero]), fun j ↦ ?_⟩
      have derivative : (pderiv j P).IsHomogeneous 2 := hom.pderiv
      rw [derivative.eval_smul,hit.2 j,mul_zero]
    have ev := normHit.1
    have dx := normHit.2 0
    rw [top] at ev dx
    simp at ev
    simp [pderiv_X] at dx
    have hc : c = -(3*a*r^2+2*b*r) := by linear_combination dx
    have hd : d = 2*a*r^3+b*r^2 := by linear_combination ev-r*dx
    apply noSquare (X 0-C r*X 1) (C a*X 0+C (b+2*a*r)*X 1) _ (by simp)
    apply MvPolynomial.funext
    intro x
    rw [top]
    simp [hc,hd]
    ring

/-- Every reduced binary homogeneous cubic meets the pointwise conclusion
of `Claim.cubicRatio`, including cubics whose three geometric roots do not split over k. -/
theorem cubicRatio_binaryPointwise (P : Poly k 2) (hom : P.IsHomogeneous 3)
    (sq : Squarefree (geometric P)) (pc : Nat.Coprime 3 (ringChar k)) (U : k) (hu : U≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (z : Vec k 3) :
    ‖extensionSum (ratioPhase P U) (Algebra.ofId k (Alg k)) ψ z‖ ≤ 8 * residueSize k^2 := by
  have nz : P≠0 := fun e ↦ sq.ne_zero (by simp [e,geometric])
  exact cubicRatio_smoothPointwise (Or.inl rfl) P hom nz
    (squarefreeBinaryCubicSmooth _ (hom.map _) sq) pc U hu ψ nt z

end DimensionGrowth
