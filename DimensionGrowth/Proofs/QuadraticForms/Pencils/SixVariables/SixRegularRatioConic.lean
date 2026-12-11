/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilEndpoints
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFiniteSums
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! At fixed nonzero U the two square classes of the ratio conic account
for every rational ratio. On each conic the tangent Gauss factor depends
only on the regular normal parameter and the remaining phase is linear
in the dilation. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

private theorem roots_sum (odd : ringChar k≠2) (a : k) (c : ℂ) :
    (∑ s : k, if s^2=a then c else 0)=((quadraticChar k a:ℂ)+1)*c := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  congr 1
  have count := quadraticChar_card_sqrts odd a
  simp only [Set.toFinset_ofPred] at count
  exact_mod_cast count

/-- At each ratio, the two twists have exactly two rational lifts in total. -/
theorem ratioConic_twoTwists (odd : ringChar k≠2) (d : k) (hd : ¬IsSquare d) (a : k) (c : ℂ) :
    (∑ s : k, if s^2=a then c else 0)+(∑ s : k, if s^2=d*a then c else 0)=2*c := by
  rw [roots_sum odd,roots_sum odd,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hd]
  push_cast
  ring

omit [Fintype k] in
private theorem regular_smul (P : Pencil k 6) (t : Vec k 2) (s : k) (ns : s≠0) :
    regularAt P (s • t) ↔ regularAt P t := by
  simp [regularAt,Pencil.matrix_smul,ns]

omit [Fintype k] in
private theorem phase_dilate (P : Pencil k 6) (v : Vec k 6) (l t : Vec k 2)
    (reg : regularAt P t) {s σ d : k} (ns : s≠0) (nd : d≠0) (scale : σ*s^2=d) :
    σ*pencilPhase P (σ⁻¹ • v) (σ⁻¹ • l) (s • t)=
      d*s*pencilPhase P (d⁻¹ • v) (d⁻¹ • l) t := by
  let b : Vec k 6 := fun i ↦ eval t (P.b i)+d⁻¹*v i
  let A := (P.matrix t)⁻¹
  let := invertibleOfNonzero ns
  have σnz : σ≠0 := fun z ↦ nd (by rw [←scale,z,zero_mul])
  have inv : σ⁻¹=s^2*d⁻¹ := by field_simp; linear_combination -scale
  have vec : (fun i ↦ eval (s • t) (P.b i)+(σ⁻¹ • v) i)=s^2 • b := by
    funext i; rw [(P.bquad i).eval_smul,inv]
    change s^2*eval t (P.b i)+(s^2*d⁻¹)*v i=s^2*(eval t (P.b i)+d⁻¹*v i)
    ring
  have qscale : quad A (s^2 • b)=(s^2)^2*quad A b := by
    change (s^2 • b) ⬝ᵥ A *ᵥ (s^2 • b)=(s^2)^2*(b ⬝ᵥ A *ᵥ b)
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]; ring
  simp only [pencilPhase]
  rw [vec,P.cubic.eval_smul,Pencil.matrix_smul,Matrix.inv_smul _ s (isUnit_iff_ne_zero.mpr reg),
    invOf_eq_inv,Pencil.quad_smul_matrix,qscale]
  change σ*(s^3*eval t P.C+(σ⁻¹ • l) ⬝ᵥ (s • t)-(4:k)⁻¹*(s⁻¹*((s^2)^2*quad A b)))=
    d*s*(eval t P.C+(d⁻¹ • l) ⬝ᵥ t-(4:k)⁻¹*quad A b)
  rw [smul_dotProduct,dotProduct_smul,smul_dotProduct]
  simp only [smul_eq_mul]
  rw [←scale]
  field_simp [ns,σnz]

omit [Fintype k] in
/-- Over the geometric field both rational twists have the same constant-phase
frequencies after the reciprocal twist on the covector. -/
theorem geometricTwist_constant_iff [IsAlgClosed k] (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2)
    (d : k) (nd : d≠0) :
    (∃ c : k,∀ t,regularAt P t → pencilPhase P (d⁻¹ • v) (d⁻¹ • l) t=c) ↔
    ∃ c : k,∀ t,regularAt P t → pencilPhase P v l t=c := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0<2)
  have ns : s≠0 := fun z ↦ nd (by rw [←hs,z]; simp)
  let e : Vec k 2 ≃ₗ[k] Vec k 2 := LinearEquiv.smulOfUnit (Units.mk0 s ns)
  have val (t : Vec k 2) (reg : regularAt P t) :
      pencilPhase P v l (e t)=d*s*pencilPhase P (d⁻¹ • v) (d⁻¹ • l) t := by
    change pencilPhase P v l (s • t)=_
    simpa only [inv_one,one_smul,one_mul] using phase_dilate P v l t reg ns nd (σ:=1) (by simpa using hs)
  constructor
  · rintro ⟨c,flat⟩; refine ⟨d*s*c,?_⟩
    intro t; obtain ⟨a,rfl⟩ := e.surjective t; intro reg
    have ra := (regular_smul P a s ns).mp reg
    rw [val a ra,flat a ra]
  · rintro ⟨c,flat⟩; refine ⟨c/(d*s),?_⟩
    intro t reg
    apply (eq_div_iff (mul_ne_zero nd ns)).mpr
    rw [mul_comm,←val t reg]
    exact flat _ ((regular_smul P t s ns).mpr reg)

private theorem gauss_dilate (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (P : Pencil k 6)
    (t : Vec k 2) (reg : regularAt P t) (s : k) (ns : s≠0) : gauss ψ P (s • t)=gauss ψ P t := by
  simp only [gauss,Pencil.matrix_smul,Pencil.quad_smul_matrix]
  simpa [dot,quad] using nineTangent_completeSquare ψ nt odd (P.matrix t)
    ((P.sym₀.smul _).add (P.sym₁.smul _)) reg s ns 0 0

/-- The summand of a twisted ratio conic, after replacing T by s times W. -/
def conicTerm (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) (U d ρ s : k) : ℂ :=
  let f := w+U • gradientAt F h
  let κ := 2*U*eval h F+dot w h
  ψ (U*eval h F-κ*ρ)*∑ t : Vec k 2, if regularAt P t then gauss ψ P t*
    ψ (d*s*pencilPhase P (d⁻¹ • front (n:=2) f) (d⁻¹ • back (m:=6) f) t) else 0

theorem openPair_eq_conicTerm (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) {U d ρ s : k} (nu : U≠0) (nd : d≠0)
    (nr : ρ≠0) (no : ρ≠1) (lift : s^2=d*(ρ*(1-ρ)/U)) :
    openPair ψ F P h w (U/(ρ*(1-ρ))) ρ=conicTerm ψ F P h w U d ρ s := by
  let σ := U/(ρ*(1-ρ))
  have den := mul_ne_zero nr (sub_ne_zero.mpr no.symm)
  have ns : s≠0 := fun z ↦ (mul_ne_zero nd (div_ne_zero den nu)) (by rw [←lift,z]; simp)
  have sc : σ*s^2=d := by dsimp [σ]; rw [lift]; field_simp
  have us : σ*ρ*(1-ρ)=U := by dsimp [σ]; field_simp
  change openPair ψ F P h w σ ρ=_
  simp only [openPair,conicTerm,us]
  rw [show U*(1-2*ρ)*eval h F-ρ*dot w h=U*eval h F-(2*U*eval h F+dot w h)*ρ by ring]
  congr 1
  let e : Vec k 2 ≃ₗ[k] Vec k 2 := LinearEquiv.smulOfUnit (Units.mk0 s ns)
  rw [←e.toEquiv.sum_comp]
  apply sum_congr rfl; intro t _
  rw [show e.toEquiv t=s • t from rfl]
  rw [regular_smul P t s ns]
  split_ifs with reg
  · rw [completed,gauss_dilate ψ nt odd P t reg s ns,phase_dilate P _ _ t reg ns nd sc]
  · rfl

/-- Exact finite-field descent of the unmasked regular-centre sum. It
holds for each shift and frequency and each original nonzero scalar U. -/
theorem openRatio_twoConics (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) {U : k} (nu : U≠0) (d : k) (hd : ¬IsSquare d) :
    2*(∑ ρ ∈ quadricZeroCentreRatios k,openPair ψ F P h w (U/(ρ*(1-ρ))) ρ)=
      ∑ ρ ∈ quadricZeroCentreRatios k,
        ((∑ s : k,if s^2=ρ*(1-ρ)/U then conicTerm ψ F P h w U 1 ρ s else 0)+
         (∑ s : k,if s^2=d*(ρ*(1-ρ)/U) then conicTerm ψ F P h w U d ρ s else 0)) := by
  have nd : d≠0 := fun z ↦ hd (z ▸ IsSquare.zero)
  rw [mul_sum]; apply sum_congr rfl; intro ρ hr
  obtain ⟨nr,no⟩ := (mem_filter.mp hr).2
  let a := ρ*(1-ρ)/U
  let c := openPair ψ F P h w (U/(ρ*(1-ρ))) ρ
  rw [←ratioConic_twoTwists odd d hd a c]
  congr 1
  · apply sum_congr rfl; intro s _
    split_ifs with lift
    · exact openPair_eq_conicTerm ψ nt odd F P h w nu one_ne_zero nr no (by simpa [a] using lift)
    · rfl
  · apply sum_congr rfl; intro s _
    split_ifs with lift
    · exact openPair_eq_conicTerm ψ nt odd F P h w nu nd nr no lift
    · rfl

end DimensionGrowth.SixRegularPencil
