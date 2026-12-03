/-! Exact finite certificate for the A362684 inverse-step obstruction.
Computation and formalization by Dom the Developer. -/
namespace A362684Extension
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
-- Bit j records that j is a square modulo the corresponding prime.
def tables : List (Nat × Nat) := [
  (5, 19),
  (7, 23),
  (13, 5659),
  (31, 303908791),
  (61, 1662926210933060155),
  (151, 425021430996567349671854096638566139059703607),
  (331, 1699862450396214707451032248524258986690879262815509236256504669919126981816691668543982116676518515),
  (1321, 45408109794354342465394915427082118729132682464702906038121020011325643934006239461208984739657931016066192314240615027501838970337806756382646258630204649079717823148370834256488241929127839343514853732572730623967126769174626180533730283267645174397222207143336971981961213230027432937505013335207470383180288969663402060987626804211228507160957161378989746296055257477827002774694135470795104127)]

def soundTable (l bits : Nat) : Bool :=
  (List.range l).all fun x => bits.testBit (x*x % l)

theorem square_tables_cover : tables.all (fun (l, bits) => soundTable l bits) = true := by decide

theorem exponent_period : tables.all (fun (l, _) => 2^60 % l == 1) = true := by decide

def obstructed (a b : Nat) : Bool :=
  let u := 2^a
  let v := 2^b
  let q := 7678439 + 4*v
  let d := (4*u+1)^2 + 4*v*q - 8
  tables.any fun (l, bits) => q % l == 0 || !(bits.testBit (d % l))

theorem every_class_obstructed :
    (List.range 60).all (fun a => (List.range 60).all (obstructed a)) = true := by decide

#print axioms square_tables_cover
#print axioms exponent_period
#print axioms every_class_obstructed
end A362684Extension
