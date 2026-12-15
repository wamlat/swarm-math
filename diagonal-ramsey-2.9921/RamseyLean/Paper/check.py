"""Reproduce the three finite parts of the argument, in dependency order."""
import normal, gamma, cover

if __name__=='__main__':
    normal.verify()
    gamma.verify()
    cover.verify()
