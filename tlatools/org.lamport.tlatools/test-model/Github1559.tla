----------------------------- MODULE Github1559 -----------------------------
\* https://github.com/tlaplus/tlaplus/issues/1559

VARIABLE light

Init == light = "red"

RedToGreen == light = "red" /\ light' = "green"
GreenToYellow == light = "green" /\ light' = "yellow"
YellowToRed == light = "yellow" /\ light' = "red"

Next == \/ RedToGreen
        \/ GreenToYellow
        \/ YellowToRed

Spec == Init /\ [][Next]_light

FairSpec == Spec /\ WF_light(Next)

NoWitness == ~(light = "yellow" ~> light = "red")

Cycles == ~(/\ (light = "red")    ~> (light = "green")
            /\ (light = "green")  ~> (light = "yellow")
            /\ (light = "yellow") ~> (light = "red"))

PrefixedInit == light = "boot"

PrefixedNext == \/ light = "boot" /\ light' = "red"
                \/ Next

PrefixedFairSpec ==
    PrefixedInit /\ [][PrefixedNext]_light /\ WF_light(PrefixedNext)
=============================================================================
