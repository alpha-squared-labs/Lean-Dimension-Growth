/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConicCharacter
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConstantRows
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroConicGauss
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The punctured ratio conic has a square-root error at every regular
normal parameter. On a nonzero completed-phase numerator its constant
term is confined to at most 9q normal parameters. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

def ratioTrace (ψ : AddChar k ℂ) (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2) (U d B C : k) : ℂ :=
  ∑ t : Vec k 2,if regularAt P t then (quadraticChar k (-(P.matrix t).det):ℂ)*
    ∑ ρ ∈ quadricZeroCentreRatios k,quadricConicFibreSum ψ U d (d*pencilPhase P v l t) B C ρ else 0

private theorem ratioTrace_eq (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8)
    (U d : k) (nu : U≠0) :
    let f := w+U • gradientAt F h
    let κ := 2*U*eval h F+dot w h
    let c := U*eval h F
    (∑ r ∈ quadricZeroCentreRatios k, ∑ s : k, if s^2=d*(r*(1-r)/U) then
      characterTerm ψ F P h w U d r s else 0) =
      ratioTrace ψ P (d⁻¹ • front (n:=2) f) (d⁻¹ • back (m:=6) f) U d (-κ) c := by
  intro f κ c
  let v := d⁻¹ • front (n:=2) f
  let l : Vec k 2 := d⁻¹ • back (m:=6) f
  change (∑ r ∈ quadricZeroCentreRatios k, ∑ s : k, if s^2=d*(r*(1-r)/U) then
    ∑ t : Vec k 2, if regularAt P t then (quadraticChar k (-(P.matrix t).det):ℂ)*
      ψ ((c-κ*r)+d*s*pencilPhase P v l t) else 0 else 0)=ratioTrace ψ P v l U d (-κ) c
  let add (t : Vec k 2) (s r : k) := ψ ((d*pencilPhase P v l t)*s+(-κ)*r+c)
  have phase (t : Vec k 2) (s r : k) : ψ ((c-κ*r)+d*s*pencilPhase P v l t)=add t s r := by
    dsimp only [add]; congr 1; ring
  have keep (s r : k) : s^2=d*(r*(1-r)/U) ↔ s^2*U=d*r*(1-r) := by field_simp [nu]
  let term (t : Vec k 2) (s r : k) : ℂ :=
    if regularAt P t ∧ s^2*U=d*r*(1-r) then (quadraticChar k (-(P.matrix t).det):ℂ)*add t s r else 0
  have mask (r s : k) :
      (if s^2*U=d*r*(1-r) then ∑ t : Vec k 2, if regularAt P t then
        (quadraticChar k (-(P.matrix t).det):ℂ)*add t s r else 0 else 0) = ∑ t : Vec k 2, term t s r := by
    by_cases ok : s^2*U=d*r*(1-r) <;> simp [term,ok]
  unfold ratioTrace quadricConicFibreSum
  simp only [phase,keep,sum_filter,mask]
  calc
    _ = ∑ r ∈ quadricZeroCentreRatios k, ∑ t : Vec k 2, ∑ s : k, term t s r :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ t : Vec k 2, ∑ r ∈ quadricZeroCentreRatios k, ∑ s : k, term t s r := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro t _
      by_cases reg : regularAt P t <;> simp [term,reg,add,mul_sum,mul_ite]

/-- The original pair of rational twists, at the fixed scalar U and
before the final multiplier q, is the average of these two Fourier sums. -/
theorem conicAverage_eq_ratioTraces (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8)
    {U : k} (nu : U≠0) (d : k) :
    let f := w+U • gradientAt F h
    let κ := 2*U*eval h F+dot w h
    let c := U*eval h F
    conicAverage U d (characterTerm ψ F P h w U)=
      (ratioTrace ψ P (front (n:=2) f) (back (m:=6) f) U 1 (-κ) c+
       ratioTrace ψ P (d⁻¹ • front (n:=2) f) (d⁻¹ • back (m:=6) f) U d (-κ) c)/2 := by
  intro f κ c
  simpa only [conicAverage, sum_add_distrib, one_mul, inv_one, one_smul] using
    congrArg₂ (fun a b : ℂ ↦ (a+b)/2) (ratioTrace_eq ψ F P h w U 1 nu) (ratioTrace_eq ψ F P h w U d nu)

theorem ratioTrace_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (P : Pencil k 6)
    (v : Vec k 6) (l : Vec k 2) {U d : k} (nu : U≠0) (nd : d≠0) (B C : k)
    (nonzero : B≠0 ∨ pencilNumerator P v l≠0) :
    ‖ratioTrace ψ P v l U d B C‖≤residueSize k^2*(2*Real.sqrt (residueSize k)+11) := by
  let q := residueSize k
  let N := pencilNumerator P v l
  let D := univ.filter fun t : Vec k 2 ↦ regularAt P t ∧ B=0 ∧ eval t N=0
  have small : D.card≤9*Fintype.card k := by
    rcases nonzero with b|n
    · simp [D,b]
    let V := {t : Vec k 2 | eval t N=0}
    have sub : (D : Set (Vec k 2))⊆V := fun t ht ↦ (mem_filter.mp ht).2.2.2
    have size := Set.ncard_le_ncard sub (Set.toFinite V)
    rw [Set.ncard_coe_finset] at size
    have zeros := finiteFieldPolynomial_zeroCard (n:=1) N n
    rw [pow_one] at zeros
    exact size.trans (zeros.trans (Nat.mul_le_mul_right _ (Pencil.graphDegrees k P v l).2.2.1))
  let e := 2*Real.sqrt q+2
  have positive : 0≤q := Nat.cast_nonneg _
  have ep : 0≤e := by dsimp [e]; positivity
  unfold ratioTrace
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ t : Vec k 2, ((if t∈D then q else 0)+e) := by
      apply sum_le_sum; intro t _
      by_cases reg : regularAt P t
      · simp only [reg, ite_true, norm_mul]
        have sign : ‖(quadraticChar k (-(P.matrix t).det):ℂ)‖=1 := by
          rcases quadraticChar_dichotomy (neg_ne_zero.mpr reg) with z|z <;> rw [z] <;> norm_num
        rw [sign,one_mul]
        let A := d*pencilPhase P v l t
        let H := ∑ r ∈ quadricZeroCentreRatios k,quadricConicFibreSum ψ U d A B C r
        let main := if A=0 ∧ B=0 then (Fintype.card k:ℂ)*ψ C else 0
        have est : ‖H-main‖≤e := quadricConic_punctured_bound ψ nt odd (kloosterman_weilBound ψ nt odd) U d A B C nu nd
        have flat : A=0 ∧ B=0 ↔ t∈D := by
          have val := Pencil.det_mul_phase P v l t reg
          simp [D,reg,A,nd,N,←val,show (P.matrix t).det≠0 from reg,and_comm]
        have mnorm : ‖main‖=(if t∈D then q else 0) := by
          simp only [main,flat]; split_ifs <;> simp [q,residueSize]
        exact (norm_le_norm_sub_add H main).trans (by linarith [mnorm,est])
      · simp [reg,D,ep]
    _ = (D.card:ℝ)*q+q^2*e := by
      rw [sum_add_distrib,←sum_filter]; simp [q,residueSize,nsmul_eq_mul,Fintype.card_pi]
    _ ≤ _ := by
      have card : (D.card:ℝ)≤9*q := by change (D.card:ℝ)≤9*(Fintype.card k:ℝ); exact_mod_cast small
      change _≤q^2*(2*Real.sqrt q+11)
      dsimp only [e]
      nlinarith [mul_le_mul_of_nonneg_right card positive]

omit [Fintype k] in
private theorem geometric_numerator (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2) :
    let ι := algebraMap k (Alg k)
    geometric (pencilNumerator P v l) =
      pencilNumerator (SixRegular.geometricPencil P) (extendVec ι v) (extendVec ι l) := by
  intro ι
  let G := SixRegular.geometricPencil P
  let φ := MvPolynomial.map (σ:=Fin 2) ι
  have matrices : G.M₀=P.M₀.map ι ∧ G.M₁=P.M₁.map ι := by
    constructor
    · simpa [G,Pencil.matrix,MovingEightPair.geometricMember] using SixRegular.geometricPencil_matrix P ![1,0]
    · simpa [G,Pencil.matrix,MovingEightPair.geometricMember] using SixRegular.geometricPencil_matrix P ![0,1]
  have matrix : φ.mapMatrix (pencilPolynomial P)=pencilPolynomial G := by
    ext i j
    simp [RingHom.mapMatrix_apply,pencilPolynomial,matrices.1,matrices.2,φ]
  let b (i : Fin 6) := P.b i + C (v i)
  have vec : φ ∘ b=fun i ↦ G.b i+C (extendVec ι v i) := by
    funext i; change φ (P.b i+C (v i))=φ (P.b i)+C (ι (v i))
    simp [φ]
  have linear : φ (linForm l)=linForm (extendVec ι l) := by simp [linForm,φ,extendVec]
  change φ ((P.C+linForm l)*(pencilPolynomial P).det-C (4:k)⁻¹*dotProduct b ((pencilPolynomial P).adjugate.mulVec b))=_
  rw [map_sub,map_mul,map_add,linear,RingHom.map_det,matrix,map_mul,RingHom.map_dotProduct,vec]
  simp only [Function.comp_def,RingHom.map_mulVec,← RingHom.mapMatrix_apply,RingHom.map_adjugate,matrix]
  have val (i : Fin 6) : φ (b i)=G.b i+C (extendVec ι v i) := congrFun vec i
  simp only [val]
  change _=pencilNumerator G (extendVec ι v) (extendVec ι l)
  simp only [φ,MvPolynomial.map_C,map_inv₀,map_ofNat]
  rfl

omit [Fintype k] in
private theorem constant_of_twistNumerator_zero (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2) {d : k}
    (nd : d≠0) (zero : pencilNumerator P (d⁻¹ • v) (d⁻¹ • l)=0) :
    let ι := algebraMap k (Alg k)
    let G := SixRegular.geometricPencil P
    ∃ c,∀ t,regularAt G t → pencilPhase G (extendVec ι v) (extendVec ι l) t=c := by
  intro ι G
  apply (geometricTwist_constant_iff G _ _ (ι d) ((map_ne_zero ι).mpr nd)).mp
  refine ⟨0,fun t reg ↦ ?_⟩
  have scale {n : ℕ} (z : Vec k n) : extendVec ι (d⁻¹ • z)=(ι d)⁻¹ • extendVec ι z := by
    funext i; exact (map_mul ι _ _).trans (by rw [map_inv₀]; rfl)
  have eq : geometric (pencilNumerator P (d⁻¹ • v) (d⁻¹ • l))=
      pencilNumerator G (extendVec ι (d⁻¹ • v)) (extendVec ι (d⁻¹ • l)) := geometric_numerator P _ _
  rw [zero,geometric,map_zero,scale,scale] at eq
  have val := Pencil.det_mul_phase G ((ι d)⁻¹ • extendVec ι v) ((ι d)⁻¹ • extendVec ι l) t reg
  rw [←eq,map_zero] at val
  exact (mul_eq_zero.mp val).resolve_left reg

/-- A scalar outside the geometric constant-phase locus has nonzero completed
numerator on each of the two rational twists. -/
theorem twistNumerator_ne_zero (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) {U d : k}
    (nu : U≠0) (nd : d≠0) (nonconstant : U∉constantScalars F P h w) :
    let f := w+U • gradientAt F h
    pencilNumerator P (d⁻¹ • front (n:=2) f) (d⁻¹ • back (m:=6) f)≠0 := by
  intro f zero
  let ι := algebraMap k (Alg k)
  have shift : extendVec ι f=extendVec ι w+ι U • gradientAt (geometric F) (extendVec ι h) := by
    funext i
    change ι (w i + U * eval h (pderiv i F))=ι (w i)+ι U * eval (extendVec ι h) (pderiv i (MvPolynomial.map ι F))
    rw [map_add,map_mul,MvPolynomial.map_eval,pderiv_map]; rfl
  apply nonconstant
  refine mem_filter.mpr ⟨mem_univ _,nu,?_⟩
  change ι U∈SixRegular.constantPhaseScales (SixRegular.geometricPencil P) (geometric F) (extendVec ι h) (extendVec ι w)
  unfold SixRegular.constantPhaseScales
  simp only [Set.mem_ofPred_eq]
  rw [←shift]
  exact constant_of_twistNumerator_zero P (front (n:=2) f) (back (m:=6) f) nd zero

/-- At every nonconstant scalar the average over both original rational twists
has a square-root saving, uniformly in the pencil and the covectors. -/
theorem nonconstantConicAverage_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) {U d : k} (nu : U≠0) (nd : d≠0)
    (nonconstant : U∉constantScalars F P h w) :
    ‖conicAverage U d (characterTerm ψ F P h w U)‖≤residueSize k^2*(2*Real.sqrt (residueSize k)+11) := by
  let f := w+U • gradientAt F h
  let κ := 2*U*eval h F+dot w h
  let c := U*eval h F
  let T (a : k) := ratioTrace ψ P (a⁻¹ • front (n:=2) f) (a⁻¹ • back (m:=6) f) U a (-κ) c
  let M := residueSize k^2*(2*Real.sqrt (residueSize k)+11)
  have each (a : k) (nz : a≠0) : ‖T a‖≤M :=
    ratioTrace_bound ψ nt odd P _ _ nu nz (-κ) c (Or.inr (twistNumerator_ne_zero F P h w nu nz nonconstant))
  have avg : conicAverage U d (characterTerm ψ F P h w U)=(T 1+T d)/2 := by
    simpa only [T,inv_one,one_smul] using conicAverage_eq_ratioTraces ψ F P h w nu d
  rw [avg,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact (norm_add_le _ _).trans ((add_le_add (each 1 one_ne_zero) (each d nd)).trans_eq (by ring))

/-- In the normalized two-endpoint transform, each nonconstant scalar
costs at most q³(2√q+23), including the translated determinant masks. -/
theorem nonconstantScales_bound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 6) (reg : P.regular)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k 8) (S : Finset k) (keep : ∀ U∈S,U≠0 ∧ U∉constantScalars F P h w) :
    ‖regularScalesPiece ψ F P h w S‖≤(S.card:ℝ)*residueSize k^3*(2*Real.sqrt (residueSize k)+23) := by
  let q := residueSize k
  have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨d,ns⟩ := FiniteField.exists_nonsquare (F:=k) odd
  have nd : d≠0 := fun z ↦ ns (z ▸ IsSquare.zero)
  let R := quadricZeroCentreRatios k
  let pair (U r : k) := regularPair ψ F P h w (U/(r*(1-r))) r
  let cover (U r : k) := openPair ψ F P h w (U/(r*(1-r))) r
  have each (U : k) (hu : U∈S) : ‖∑ r ∈ R,pair U r‖≤q^5*(2*Real.sqrt q+23) := by
    obtain ⟨nu,nonconstant⟩ := keep U hu
    have total : (∑ r ∈ R,cover U r)=(Fintype.card k:ℂ)^3*conicAverage U d (characterTerm ψ F P h w U) := by
      have id := openRatio_twoConics ψ nt odd F P h w nu d ns
      have eq (a r s : k) := conicTerm_eq_character ψ nt odd F P h w U a r s
      have normalize : (∑ r ∈ R,cover U r)=conicAverage U d (conicTerm ψ F P h w U) := by
        apply (eq_div_iff (by norm_num : (2:ℂ)≠0)).mpr
        rw [mul_comm]; exact id
      rw [normalize]
      simp only [conicAverage,eq,mul_div_assoc',mul_sum,mul_add,mul_ite,mul_zero]
    have openBound : ‖∑ r ∈ R,cover U r‖≤q^3*(q^2*(2*Real.sqrt q+11)) := by
      rw [total,norm_mul,norm_pow,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (nonconstantConicAverage_bound ψ nt odd F P h w nu nd nonconstant)
        (pow_nonneg pos.le 3)
    have diff : ‖(∑ r ∈ R,cover U r)-(∑ r ∈ R,pair U r)‖≤q*(12*q^4) := by
      rw [←sum_sub_distrib]; apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _r ∈ R,12*q^4 := by
          apply sum_le_sum; intro r hr
          obtain ⟨nr,no⟩ := (mem_filter.mp hr).2
          exact endpoint_error ψ nt odd hom P reg model h w _ r (div_ne_zero nu (mul_ne_zero nr (sub_ne_zero.mpr no.symm)))
        _ ≤ q*(12*q^4) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr R.card_le_univ) (by positivity)
    have tri := norm_le_norm_sub_add (∑ r ∈ R,pair U r) (∑ r ∈ R,cover U r)
    rw [norm_sub_rev] at tri
    linarith
  rw [regularScalesPiece,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have bound := (norm_sum_le ..).trans (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul] at bound
  apply (mul_le_mul_of_nonneg_left bound (sq_nonneg q⁻¹)).trans
  change q⁻¹^2*((S.card:ℝ)*(q^5*(2*Real.sqrt q+23)))≤(S.card:ℝ)*q^3*(2*Real.sqrt q+23)
  apply le_of_eq; field_simp [pos.ne']

end DimensionGrowth.SixRegularPencil
