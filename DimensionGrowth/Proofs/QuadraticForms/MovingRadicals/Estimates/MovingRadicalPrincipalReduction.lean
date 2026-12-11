/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalNonzeroCentres
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalDeletedRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalFiniteCentreRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRowTheorem
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! Only the principal chart remains after the uniform deleted-direction estimates. Both sums use the very same endpoint tests. -/
public noncomputable section
open Module Matrix MvPolynomial NumberField Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open RegularRadical MovingEightPair

@[expose] def principalCentreRows (N : ℕ) : Prop :=
  ∃ b C p e : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k → N<ringChar k →
    ∀ (r f : ℕ),4≤r → r+f<N → f≤3 → (f=0 → 5≤r ∧ N+8≤3*r) → (0<f → N+2≤3*r) →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),geoForm 3 F → effective F=N+2 → finrank k P.commonRadical=f →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
      (∀ t : Vec (Alg k) 2,(geometricMember P t).rank≤r) →
    ∀ (I : Fin r ↪ Fin N) (d : ℕ) (D : Poly k 2),r≤d → d≤r+2 → D.IsHomogeneous d → D≠0 →
      (∀ t,eval t D≠0 → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
      (0<f → ∃ a∈P.commonRadical,∀ t,eval t D≠0 → eval t (radicalOutput P a)≠0) →
      ∃ (u : ℕ) (E : Poly k 2),0<u ∧ u≤e ∧ E.IsHomogeneous u ∧ E≠0 ∧
        (∀ t,eval t E≠0 → eval t D≠0) ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
          fitsFifth (fun z ↦ if front z=0 then 0 else genericPart ψ F (fun t ↦ eval t E≠0) (fun t ↦ eval t E≠0) (front z) (back z)) C b

private theorem splitPrincipal {k : Type} [Field k] [Fintype k] {N : ℕ} (ψ : AddChar k ℂ)
    (F : Poly k (N+2)) (M : MaskedRay.EndpointOpen k) (h w : Vec k (N+2)) :
    scalarPiece ψ F (endpoint {t | M.test t})
      (fun h x a b ↦ a*b*(a+b)≠0 ∧ back (m:=N) (n:=2) (x+(b/(a+b)) • h)≠0) h w=
      genericPart ψ F M.test M.test h w+MaskedRay.deletedPart ψ F M h w := by
  unfold genericPart MaskedRay.deletedPart scalarPiece phaseSum
  rw [←mul_add];apply congrArg (_*·)
  rw [←sum_add_distrib];apply sum_congr rfl;intro a _
  rw [←sum_add_distrib];apply sum_congr rfl;intro b _
  rw [←sum_add_distrib];apply sum_congr rfl;intro x _
  let t := back (m:=N) (n:=2) (x+(b/(a+b)) • h)
  have same : endpoint {t | M.test t}=M.mask (N:=N) := rfl
  rw [same]
  have eq : ({x : Vec k (N+2) | M.test (back (m:=N) x)})=M.mask := rfl
  rw [eq]
  by_cases keep : M.test t
  · have nz : t≠0 := fun eq ↦ M.zero (eq ▸ keep)
    dsimp only [t] at keep nz
    simp [keep,nz]
  · dsimp only [t] at keep
    simp [keep]

theorem nonzeroCentreRows_of_principal (N : ℕ) (seven : 7≤N) (base : principalCentreRows N) :
    nonzeroCentreRows N := by
  obtain ⟨b,C,p,e,core⟩ := base
  let g := max 1 e
  obtain ⟨q,A,rays⟩ := maskedDeletedRows N g seven (by dsimp [g];omega)
  refine ⟨b+q,C+A,p,e,?_⟩
  intro k _ _ char high r f four moving small empty active P F geo full dim model floor upper I d D lo hi hom dn chart live
  have nz (i : ℕ) (pos : 0 < i) (cap : i≤3) : (i:k)≠0 := fun z ↦ (show i < ringChar k by omega).not_ge
    (Nat.le_of_dvd pos ((ringChar.spec k i).mp z))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have card : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨u,E,pos,cap,homE,nzE,sub,pr⟩ := core k char high r f four moving small empty active P F geo full dim
    model floor upper I d D lo hi hom dn chart live
  let M := MaskedRay.EndpointOpen.ofForm E homE pos
  have div : MaskedRay.rayDivisor M g := by
    have bound : u≤g := cap.trans (le_max_right ..)
    let L : Poly k 2 := X 0
    have linear : L.IsHomogeneous 1 := isHomogeneous_X k _
    have hdeg := homE.mul (linear.pow (g-u))
    simp only [one_mul] at hdeg
    refine ⟨E*L^(g-u),by simpa only [show u+(g-u)=g by omega] using hdeg,
      mul_ne_zero nzE (pow_ne_zero _ (MvPolynomial.X_ne_zero _)),?_⟩
    intro t z
    rw [map_mul,mul_ne_zero_iff] at z
    exact z.1
  have ranks (t : Vec k 2) (nz : t≠0) : 3≤(P.matrix t).rank ∧ (P.matrix t).rank<N := by
    let ι := algebraMap k (Alg k)
    have e : geometricMember P (extendVec ι t)=(P.matrix t).map ι := Pencil.matrix_map_direction P ι t
    have high := upper (extendVec ι t)
    rw [e,matrixRank_map] at high
    exact ⟨Pencil.groundRank P floor t nz,by omega⟩
  refine ⟨u,E,pos,cap,homE,nzE,sub,?_⟩
  intro ψ nt
  have row := rays k card P F geo.1 full model ranks M div ψ nt (by omega)
  have both := fitsFifth_add (Nat.cast_nonneg C) (Nat.cast_nonneg A) (pr ψ nt) row
  rw [Nat.cast_add]
  convert both using 1
  funext z
  by_cases gone : front (m:=N+2) (n:=N+2) z=0
  · simp [gone]
  · simp only [ite_eq_right gone]
    exact splitPrincipal ψ F M (front z) (back z)

theorem movingRadicals_of_principal (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds)
    (rows : ∀ N : ℕ,7≤N → principalCentreRows N) : Claim.movingRadicals :=
  movingRadicals_of_nonzeroCentres regular seven (fun N h ↦ nonzeroCentreRows_of_principal N h (rows N h))

end DimensionGrowth.MovingRadical
