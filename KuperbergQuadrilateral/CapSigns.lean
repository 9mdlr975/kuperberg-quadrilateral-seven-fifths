module

public import KuperbergQuadrilateral.CapAreas
public import KuperbergQuadrilateral.Certificate

@[expose] public section

/-!
# Signed areas without a contact-order hypothesis

The anchors are the ends of the horizontal unit-radius base. When the middle
point is horizontally between the other two, split vertically through it.
When it lies outside their interval, either delete an endpoint or bound the
signed area by interpolation between a quadrilateral and a triangle. This
also handles repeated points and caps with empty interior.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K : Set Plane} {P Q S : Plane}

namespace Base

def L : Plane := ![-1,0]
def R : Plane := ![1,0]

/-- Twice the signed area of the clockwise path from L to R via P and Q. -/
def two (P Q : Plane) := (1+Q 0)*P 1 + (1-P 0)*Q 1

def three (P Q S : Plane) :=
  (1+Q 0)*P 1 + (S 0-P 0)*Q 1 + (1-Q 0)*S 1

theorem one_bound (h : Body K) (hl : L ∈ K) (hr : R ∈ K) (hp : P ∈ K) :
    P 1 ≤ area K := by
  have ht := h.tri hl hr hp
  simp only [L,R,turn,Matrix.cons_val_zero,Matrix.cons_val_one] at ht
  linarith

theorem two_bound (h : Body K) (hl : L ∈ K) (hr : R ∈ K) (hp : P ∈ K) (hq : Q ∈ K) :
    two P Q ≤ 2*area K := by
  have ht := h.four hl hr hq hp
  simp only [L,R,turn,Matrix.cons_val_zero,Matrix.cons_val_one] at ht
  unfold two
  linarith

theorem ordered (h : Body K) (hl : L ∈ K) (hr : R ∈ K)
    (hp : P ∈ K) (hq : Q ∈ K) (hs : S ∈ K)
    (hx : -1 ≤ Q 0) (hy : Q 0 ≤ 1) (hpq : P 0 ≤ Q 0) (hqs : Q 0 ≤ S 0) :
    three P Q S ≤ 2*area K := by
  have hz : ![Q 0,0] ∈ K := horizontal_mem h.cv hl hr hx hy
  have h₁ := (h.cutLow 1 0 (Q 0)).four (A := L) (B := ![Q 0,0]) (C := Q) (D := P)
    ⟨hl,by simpa [level,L] using hx⟩ ⟨hz,by simp [level]⟩
    ⟨hq,by simp [level]⟩ ⟨hp,by simpa [level] using hpq⟩
  have h₂ := (h.cutHigh 1 0 (Q 0)).four (A := ![Q 0,0]) (B := R) (C := S) (D := Q)
    ⟨hz,by simp [level]⟩ ⟨hr,by simpa [level,R] using hy⟩
    ⟨hs,by simpa [level] using hqs⟩ ⟨hq,by simp [level]⟩
  simp only [L,R,turn,Matrix.cons_val_zero,Matrix.cons_val_one] at h₁ h₂
  unfold three
  linarith only [h₁,h₂,h.cut (r := 1) (s := 0) (Or.inl one_ne_zero) (Q 0)]

theorem three_bound (h : Body K) (hl : L ∈ K) (hr : R ∈ K)
    (hp : P ∈ K) (hq : Q ∈ K) (hs : S ∈ K)
    (hx : -1 ≤ Q 0) (hy : Q 0 ≤ 1) (hz : 0 ≤ Q 1) :
    three P Q S ≤ 2*area K := by
  have hp' := one_bound h hl hr hp
  have hs' := one_bound h hl hr hs
  rcases le_or_gt (S 0) (P 0) with hsp|hsp
  · unfold three
    linarith only [mul_le_mul_of_nonneg_left hp' (show 0 ≤ 1+Q 0 by linarith),
      mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr hsp) hz]
  have hw := two_bound h hl hr hp hs
  unfold two at hw
  rcases lt_or_ge (Q 0) (P 0) with hqp|hpq
  · rcases le_or_gt ((1+Q 0)*P 1) ((1+P 0)*Q 1) with h₀|h₀
    · have ht := two_bound h hl hr hq hs
      unfold two at ht
      unfold three
      linarith only [h₀,ht]
    · apply le_of_mul_le_mul_left _ (show 0 < 1+P 0 by linarith)
      unfold three
      linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+Q 0 by linarith),
        mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hqp.le),
        mul_nonneg (sub_nonneg.mpr hsp.le) (sub_nonneg.mpr h₀.le)]
  rcases le_or_gt (Q 0) (S 0) with hqs|hqs
  · exact ordered h hl hr hp hq hs hx hy hpq hqs
  rcases le_or_gt ((1-Q 0)*S 1) ((1-S 0)*Q 1) with h₀|h₀
  · have ht := two_bound h hl hr hp hq
    unfold two at ht
    unfold three
    linarith only [h₀,ht]
  · apply le_of_mul_le_mul_left _ (show 0 < 1-S 0 by linarith)
    unfold three
    linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hqs.le),
      mul_nonneg (sub_nonneg.mpr hsp.le) (sub_nonneg.mpr h₀.le)]

end Base

def encoded (p : Plane) := (zCoord p,6*tCoord p)

theorem MidBody.anchors (h : MidBody K) :
    Base.L ∈ capChart '' cap K ∧ Base.R ∈ capChart '' cap K := by
  refine ⟨⟨_,h.cap_left,?_⟩,⟨_,h.cap_bottom,?_⟩⟩ <;>
    norm_num [Base.L,Base.R,capChart_apply,zCoord,tCoord,ML,MB]

theorem MidBody.pair_row (h : MidBody K) (hp : P ∈ cap K) (hq : Q ∈ cap K) :
    0 ≤ 6*(2*capArea K - (encoded P).1 - (encoded Q).1) +
      Cert.cross (encoded P) (encoded Q) := by
  have he := Base.two_bound (h.cap_body.image capChart) h.anchors.1 h.anchors.2
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  rw [capChart_area] at he
  simp only [Base.two,capChart_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  unfold Cert.cross encoded
  linarith only [he]

theorem MidBody.triple_row (h : MidBody K)
    (hp : P ∈ cap K) (hq : Q ∈ cap K) (hs : S ∈ cap K) :
    0 ≤ 6*(2*capArea K - (encoded P).1 - (encoded S).1) +
      Cert.cross (encoded P) (encoded Q) + Cert.cross (encoded Q) (encoded S) := by
  obtain ⟨hz,_,hx,hy⟩ := h.cap_bounds hq
  have he := Base.three_bound (h.cap_body.image capChart) h.anchors.1 h.anchors.2
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (mem_image_of_mem _ hs)
    (by rw [capChart_apply]; change -1 ≤ tCoord Q; linarith)
    (by rw [capChart_apply]; change tCoord Q ≤ 1; linarith)
    (by rw [capChart_apply]; exact hz)
  rw [capChart_area] at he
  simp only [Base.three,capChart_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  unfold Cert.cross encoded
  linarith only [he]

end KuperbergQuadrilateral
